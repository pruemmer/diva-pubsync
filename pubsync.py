#!/usr/bin/env python3
"""
pubsync – keep DiVA publication lists in sync with DBLP.

For every person in the configuration file the script

  1. downloads the person's DBLP record list  (https://dblp.org/pid/<pid>.xml)
  2. downloads the person's DiVA records       (export.jsf, format "csvall2")
  3. matches the two lists (DOI first, then exact / fuzzy title)
  4. reports
       * DBLP publications missing in DiVA
       * metadata inconsistencies (title, year, DOI, authors, pages, type)
       * DiVA records that lack the required organisation labels
         (default: "Computer Systems" and "Division of Computer Systems")
       * DiVA records not found on DBLP, and likely DiVA duplicates

Output: a console summary, plus report.md and issues.csv in --out-dir.
With --bibtex, BibTeX for the missing publications is fetched from DBLP
(missing_<person>.bib), ready for DiVA's BibTeX import.

Only the Python standard library is needed (Python >= 3.11 for TOML configs;
older versions can use a JSON config with the same structure).

Usage:
    python3 pubsync.py persons.toml
    python3 pubsync.py persons.toml --person "Philipp Rümmer" --bibtex
    python3 pubsync.py persons.toml --list-orgs      # show DiVA org names seen
"""
from __future__ import annotations

import argparse
import csv
import dataclasses
import difflib
import hashlib
import io
import json
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    tomllib = None

csv.field_size_limit(sys.maxsize)

# --------------------------------------------------------------------------
# Defaults
# --------------------------------------------------------------------------

DEFAULT_SETTINGS = {
    "diva_export_url": "https://uu.diva-portal.org/smash/export.jsf",
    "diva_record_url": "https://uu.diva-portal.org/smash/record.jsf?pid=",
    "dblp_base_url": "https://dblp.org",
    "dblp_mirrors": ["https://dblp.uni-trier.de"],
    "contact_email": "",
    "min_year": 0,
    "max_year": 9999,
    # DBLP record kinds that are never expected in DiVA:
    #   informal  = CoRR/arXiv preprints, withdrawn = withdrawn papers,
    #   data      = artifacts/datasets (dblp <data> records)
    "skip_dblp_types": ["informal", "withdrawn", "data"],
    # "person": the person's own affiliation on the record must carry the
    #           required organisations; "record": any author's affiliation.
    "org_scope": "person",
    "title_similarity": 0.88,
    "request_delay_seconds": 2.0,
}

DEFAULT_REQUIRED_ORGS = [
    {"label": "Computer Systems",
     "names": ["Computer Systems", "Datorteknik"], "ids": []},
    {"label": "Division of Computer Systems",
     "names": ["Division of Computer Systems", "Avdelningen för datorteknik"],
     "ids": []},
]

SEVERITY_ORDER = {"error": 0, "warning": 1, "note": 2}

# --------------------------------------------------------------------------
# Normalisation helpers
# --------------------------------------------------------------------------

_TRANSLIT = str.maketrans({"ß": "ss", "æ": "ae", "ø": "o", "đ": "d", "ł": "l",
                           "þ": "th", "œ": "oe", "ı": "i", "–": "-", "—": "-"})


def fold(s: str) -> str:
    """Lower-case, strip diacritics, transliterate a few special letters."""
    s = (s or "").lower().translate(_TRANSLIT)
    s = unicodedata.normalize("NFKD", s)
    return "".join(c for c in s if not unicodedata.combining(c))


def title_words(s: str) -> str:
    return " ".join(re.findall(r"[a-z0-9]+", fold(s)))


def title_key(s: str) -> str:
    return title_words(s).replace(" ", "")


def name_variants(s: str) -> set[str]:
    """Letters-only variants of a name ('Rümmer' -> {'rummer', 'ruemmer'})."""
    low = (s or "").lower()
    german = low.replace("ä", "ae").replace("ö", "oe").replace("ü", "ue")
    return {re.sub(r"[^a-z]", "", fold(low)), re.sub(r"[^a-z]", "", fold(german))} - {""}


def norm_doi(s: str) -> str:
    s = (s or "").strip().lower()
    s = re.sub(r"^(https?://(dx\.)?doi\.org/|doi:\s*)", "", s)
    return s.strip()


def norm_org(s: str) -> str:
    return re.sub(r"\s+", " ", (s or "").strip()).casefold()


def to_int(s) -> int | None:
    m = re.search(r"\d+", str(s or ""))
    return int(m.group()) if m else None


def page_range(s: str) -> tuple[int, int | None] | None:
    """'123-140' -> (123, 140); '17' -> (17, None); article numbers -> None."""
    m = re.fullmatch(r"\s*(\d+)\s*(?:-+\s*(\d+))?\s*", (s or "").replace("–", "-"))
    if not m:
        return None
    return int(m.group(1)), (int(m.group(2)) if m.group(2) else None)


def strip_dblp_homonym(name: str) -> str:
    return re.sub(r"\s+\d{4}$", "", name or "").strip()


# --------------------------------------------------------------------------
# Data model
# --------------------------------------------------------------------------

@dataclasses.dataclass
class DivaName:
    raw: str
    name: str
    family: str
    given: str
    ids: list[str]
    orgs: list[str]
    org_ids: list[str]


@dataclasses.dataclass
class Pub:
    source: str            # "dblp" or "diva"
    key: str               # dblp key or DiVA PID
    title: str
    year: int | None
    doi: str
    authors: list[str]
    ptype: str             # normalised type (dblp vocabulary)
    raw_type: str = ""
    venue: str = ""
    pages: str = ""
    start_page: int | None = None
    end_page: int | None = None
    status: str = ""
    etal: bool = False
    name_entries: list[DivaName] = dataclasses.field(default_factory=list)


@dataclasses.dataclass
class Issue:
    person: str
    category: str          # missing | metadata | organisation | diva_only | duplicate | person
    severity: str          # error | warning | note
    dblp_key: str
    diva_pid: str
    title: str
    detail: str


@dataclasses.dataclass
class RequiredOrg:
    label: str
    names: set[str]
    ids: set[str]


@dataclasses.dataclass
class PersonSpec:
    name: str
    dblp_pid: str
    diva_person_id: str = ""
    diva_query: str = ""
    diva_names: list[tuple[str, str]] = dataclasses.field(default_factory=list)
    diva_local_ids: set[str] = dataclasses.field(default_factory=set)
    min_year: int = 0
    max_year: int = 9999
    ignore_dblp_keys: set[str] = dataclasses.field(default_factory=set)
    ignore_diva_pids: set[str] = dataclasses.field(default_factory=set)
    dblp_xml_file: str = ""
    diva_csv_file: str = ""

    @property
    def slug(self) -> str:
        return re.sub(r"[^A-Za-z0-9]+", "_", fold(self.name)).strip("_")


# --------------------------------------------------------------------------
# HTTP with polite rate limiting, retries and optional cache
# --------------------------------------------------------------------------

class BadResponse(Exception):
    def __init__(self, url: str, problem: str, data: bytes):
        self.url, self.problem, self.data = url, problem, data
        snippet = re.sub(r"\s+", " ", data[:300].decode("utf-8", "replace")).strip()
        super().__init__(f"{url}: {problem}. Response starts with: {snippet!r}")


def looks_like_dblp_xml(data: bytes) -> str | None:
    head = data[:2000].lstrip().lower()
    if not head:
        return "empty response"
    if b"<dblpperson" not in head:
        if b"<html" in head or b"<!doctype html" in head:
            return "got an HTML page instead of DBLP XML (bot protection or error page?)"
        return "response is not DBLP person XML"
    return None


def looks_like_csv(data: bytes) -> str | None:
    head = data[:500].lstrip(b"\xef\xbb\xbf \r\n\t")
    if not head:
        return "empty response"
    if head[:1] == b"<":
        return "got HTML instead of CSV (bad query or service error?)"
    return None


class Http:
    def __init__(self, contact: str, delay: float, cache_dir: Path | None,
                 max_age_hours: float, refresh: bool, verbose: bool):
        ua = "pubsync/1.0 (DiVA/DBLP consistency check"
        ua += f"; mailto:{contact})" if contact else ")"
        self.ua = ua
        self.delay = delay
        self.cache_dir = cache_dir
        self.max_age = max_age_hours * 3600
        self.refresh = refresh
        self.verbose = verbose
        self._last: dict[str, float] = {}
        if cache_dir:
            cache_dir.mkdir(parents=True, exist_ok=True)

    def get(self, url: str, validate=None) -> bytes:
        """Fetch url. If `validate(data)` is given and returns an error string,
        the response is not cached and a BadResponse is raised."""
        cache_file = None
        if self.cache_dir:
            cache_file = self.cache_dir / hashlib.sha1(url.encode()).hexdigest()
            if (not self.refresh and cache_file.exists()
                    and time.time() - cache_file.stat().st_mtime < self.max_age):
                data = cache_file.read_bytes()
                if not validate or not validate(data):
                    return data
                cache_file.unlink()   # bad response cached by an older version
        host = urllib.parse.urlsplit(url).netloc
        last_err: Exception | None = None
        for attempt in range(5):
            wait = self._last.get(host, 0) + self.delay - time.time()
            if wait > 0:
                time.sleep(wait)
            if self.verbose:
                print(f"  GET {url}", file=sys.stderr)
            req = urllib.request.Request(url, headers={
                "User-Agent": self.ua,
                "Accept": "application/xml, text/xml, text/csv, text/plain;q=0.9, */*;q=0.5"})
            try:
                with urllib.request.urlopen(req, timeout=180) as resp:
                    data = resp.read()
                    if resp.headers.get("Content-Encoding") == "gzip":
                        import gzip
                        data = gzip.decompress(data)
                self._last[host] = time.time()
                problem = validate(data) if validate else None
                if problem:
                    raise BadResponse(url, problem, data)
                if cache_file:
                    cache_file.write_bytes(data)
                return data
            except urllib.error.HTTPError as e:
                self._last[host] = time.time()
                last_err = e
                if e.code in (429, 500, 502, 503, 504):
                    retry_after = to_int(e.headers.get("Retry-After")) or 15 * (attempt + 1)
                    print(f"  {host}: HTTP {e.code}, retrying in {retry_after}s",
                          file=sys.stderr)
                    time.sleep(min(retry_after, 300))
                    continue
                raise
            except (urllib.error.URLError, TimeoutError) as e:
                last_err = e
                time.sleep(10 * (attempt + 1))
        raise RuntimeError(f"giving up on {url}: {last_err}")


# --------------------------------------------------------------------------
# DBLP
# --------------------------------------------------------------------------

def parse_dblp_xml(data: bytes) -> list[Pub]:
    root = ET.fromstring(data)
    pubs = []
    for r in root.findall("r"):
        if not len(r):
            continue
        rec = r[0]
        tag = rec.tag
        publtype = rec.get("publtype", "")
        journal = rec.findtext("journal") or ""
        title_el = rec.find("title")
        title = "".join(title_el.itertext()).strip() if title_el is not None else ""
        title = re.sub(r"\.$", "", title)
        people = rec.findall("author") or rec.findall("editor")
        authors = [strip_dblp_homonym("".join(a.itertext())) for a in people]
        doi = ""
        for ee in rec.findall("ee"):
            if "doi.org/" in (ee.text or ""):
                doi = norm_doi(ee.text)
                break
        ptype = tag
        if publtype == "informal" or journal == "CoRR":
            ptype = "informal"
        elif publtype == "withdrawn":
            ptype = "withdrawn"
        venue = journal or rec.findtext("booktitle") or rec.findtext("publisher") or ""
        vol = rec.findtext("volume")
        if journal and vol:
            venue += f" {vol}"
            if rec.findtext("number"):
                venue += f"({rec.findtext('number')})"
        pages = rec.findtext("pages") or ""
        pr = page_range(pages)
        pubs.append(Pub(
            source="dblp", key=rec.get("key", ""), title=title,
            year=to_int(rec.findtext("year")), doi=doi, authors=authors,
            ptype=ptype, raw_type=tag + (f" ({publtype})" if publtype else ""),
            venue=venue, pages=pages,
            start_page=pr[0] if pr else None, end_page=pr[1] if pr else None))
    return pubs


# --------------------------------------------------------------------------
# DiVA
# --------------------------------------------------------------------------

def split_top_level(s: str, sep: str = ";") -> list[str]:
    parts, cur, depth = [], [], 0
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth = max(0, depth - 1)
        if ch == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return [p.strip() for p in parts if p.strip()]


def parse_name_entry(entry: str) -> DivaName:
    """Parse one DiVA 'Name' entry, e.g.
    'Rümmer, Philipp [u1abc123] [0000-0002-...] (Uppsala universitet [312],
     ..., Datorteknik [11155])'"""
    m = re.match(r"[^\[(]*", entry)
    name = m.group().strip()
    rest = entry[m.end():]
    ids, groups = [], []
    depth, start, opener = 0, 0, ""
    for i, ch in enumerate(rest):
        if ch in "([":
            if depth == 0:
                start, opener = i, ch
            depth += 1
        elif ch in ")]" and depth > 0:
            depth -= 1
            if depth == 0:
                content = rest[start + 1:i]
                (ids if opener == "[" else groups).append(content.strip())
    orgs, org_ids = [], []
    for g in groups:
        for seg in re.split(r"[,;]", g):
            org_ids += [x.strip() for x in re.findall(r"\[([^\]]*)\]", seg)]
            org = re.sub(r"\[[^\]]*\]", "", seg).strip(" .")
            if org:
                orgs.append(org)
    if "," in name:
        family, given = (x.strip() for x in name.split(",", 1))
    else:
        bits = name.split()
        family, given = (bits[-1], " ".join(bits[:-1])) if bits else ("", "")
    return DivaName(entry, name, family, given, ids, orgs, org_ids)


def _col(row: dict, *names: str) -> str:
    low = {k.strip().lower(): v for k, v in row.items() if k}
    for n in names:
        v = low.get(n.lower())
        if v:
            return v.strip()
    return ""


def diva_type(pubtype: str) -> str:
    t = (pubtype or "").lower()
    if any(w in t for w in ("manuscript", "manuskript", "preprint")):
        return "informal"
    if ("proceedings" in t or "collection" in t or "samlingsverk" in t) and \
            any(w in t for w in ("editor", "redakt")):
        return "proceedings"
    if "conference" in t or "konferens" in t:
        return "inproceedings"
    if "article" in t or "artikel" in t:
        return "article"
    if "chapter" in t or "kapitel" in t:
        return "incollection"
    if "doctoral" in t or "doktor" in t:
        return "phdthesis"
    if "licentiate" in t or "licentiat" in t:
        return "licthesis"
    if "book" in t or "bok" in t:
        return "book"
    if "report" in t or "rapport" in t:
        return "report"
    if "data" in t:
        return "data"
    return "other"


def parse_diva_csv(data: bytes) -> list[Pub]:
    text = data.decode("utf-8-sig", errors="replace")
    if text.lstrip()[:1] == "<":
        raise ValueError("DiVA returned HTML instead of CSV (bad query or "
                         "service error). Try exporting the list manually as "
                         "'CSV all metadata version 2' and set diva_csv_file.")
    reader = csv.DictReader(io.StringIO(text))
    cols = {c.strip().lower() for c in (reader.fieldnames or []) if c}
    if not {"pid", "name", "title"} <= cols:
        raise ValueError(f"unexpected DiVA CSV columns: {sorted(cols)}")
    pubs = []
    for row in reader:
        pid = _col(row, "PID")
        if not pid:
            continue
        names_raw = _col(row, "Name")
        entries = split_top_level(names_raw, ";")
        etal = any(re.match(r"et al", e, re.I) for e in entries)
        parsed = [parse_name_entry(e) for e in entries if not re.match(r"et al", e, re.I)]
        title = _col(row, "Title")
        sub = _col(row, "Subtitle")
        if sub and fold(sub) not in fold(title):
            title = f"{title}: {sub}"
        pubtype = _col(row, "PublicationType")
        venue = _col(row, "Journal") or _col(row, "HostPublication") or _col(row, "Conference")
        sp, ep = to_int(_col(row, "StartPage")), to_int(_col(row, "EndPage"))
        pubs.append(Pub(
            source="diva", key=pid if pid.startswith("diva2:") else f"diva2:{pid}",
            title=title, year=to_int(_col(row, "Year")),
            doi=norm_doi(_col(row, "DOI")), authors=[p.name for p in parsed],
            ptype=diva_type(pubtype), raw_type=pubtype, venue=venue,
            pages=f"{sp}-{ep}" if sp and ep else str(sp or ""),
            start_page=sp, end_page=ep, status=_col(row, "Status"),
            etal=etal, name_entries=parsed))
    return pubs


def diva_export_url(base: str, spec: PersonSpec) -> str:
    params = {
        "format": "csvall2", "addFilename": "true",
        "aq": json.dumps([[{"personId": spec.diva_person_id}]] if spec.diva_person_id
                         else [[]], ensure_ascii=False, separators=(",", ":")),
        "aqe": "[]", "aq2": "[[]]", "onlyFullText": "false",
        "noOfRows": "5000", "sortOrder": "title_sort_asc",
        "sortOrder2": "title_sort_asc", "language": "en",
    }
    if not spec.diva_person_id:
        params.update({"searchType": "SIMPLE", "query": spec.diva_query or spec.name,
                       "af": "[]", "sf": "all"})
    return base + "?" + urllib.parse.urlencode(params, quote_via=urllib.parse.quote)


def is_person(entry: DivaName, spec: PersonSpec) -> bool:
    if spec.diva_local_ids and spec.diva_local_ids & set(entry.ids):
        return True
    for fam, giv in spec.diva_names:
        if name_variants(entry.family) & name_variants(fam):
            g1, g2 = fold(entry.given).strip(), fold(giv).strip()
            if not g1 or not g2 or g1[0] == g2[0]:
                return True
    return False


# --------------------------------------------------------------------------
# Matching and checks
# --------------------------------------------------------------------------

TYPE_COMPAT = {
    "article": {"article"},
    "inproceedings": {"inproceedings"},
    "incollection": {"incollection", "inproceedings"},
    "proceedings": {"proceedings", "book"},
    "book": {"book", "proceedings"},
    "phdthesis": {"phdthesis"},
    "mastersthesis": {"licthesis", "other"},
    "data": {"data", "other"},
}


def match_pubs(dblp: list[Pub], diva: list[Pub], threshold: float):
    pairs: list[tuple[Pub, Pub]] = []
    used_dblp, used_diva = set(), set()
    by_doi = defaultdict(list)
    for i, d in enumerate(diva):
        if d.doi:
            by_doi[d.doi].append(i)
    for j, b in enumerate(dblp):
        for i in by_doi.get(b.doi, []) if b.doi else []:
            if i not in used_diva:
                pairs.append((b, diva[i]))
                used_dblp.add(j)
                used_diva.add(i)
                break
    # title-based matching for the rest, best candidates first
    cands = []
    words_diva = {i: title_words(d.title) for i, d in enumerate(diva) if i not in used_diva}
    for j, b in enumerate(dblp):
        if j in used_dblp:
            continue
        tb = title_words(b.title)
        for i, td in words_diva.items():
            if b.year and diva[i].year and abs(b.year - diva[i].year) > 2:
                continue
            sm = difflib.SequenceMatcher(None, tb, td)
            if sm.real_quick_ratio() < threshold or sm.quick_ratio() < threshold:
                continue
            r = 1.0 if tb.replace(" ", "") == td.replace(" ", "") else sm.ratio()
            if r < threshold:
                continue
            score = r + (0.05 if diva[i].ptype in TYPE_COMPAT.get(b.ptype, {b.ptype}) else 0)
            if b.year and diva[i].year:
                score -= 0.02 * abs(b.year - diva[i].year)
            cands.append((score, j, i))
    for _, j, i in sorted(cands, reverse=True):
        if j in used_dblp or i in used_diva:
            continue
        pairs.append((dblp[j], diva[i]))
        used_dblp.add(j)
        used_diva.add(i)
    missing = [b for j, b in enumerate(dblp) if j not in used_dblp]
    diva_only = [d for i, d in enumerate(diva) if i not in used_diva]
    return pairs, missing, diva_only


def family_in(family: str, full_name: str) -> bool:
    fv = name_variants(family)
    nv = name_variants(full_name)
    return any(f in n for f in fv for n in nv)


def compare(b: Pub, d: Pub) -> list[tuple[str, str]]:
    """Return (severity, message) for metadata differences; DBLP is reference."""
    out = []
    if title_key(b.title) != title_key(d.title):
        out.append(("warning", f"title differs — DBLP: “{b.title}” | DiVA: “{d.title}”"))
    if b.year and d.year and b.year != d.year:
        st = f" (DiVA status: {d.status})" if d.status else ""
        out.append(("warning", f"year differs — DBLP: {b.year} | DiVA: {d.year}{st}"))
    elif b.year and not d.year:
        out.append(("warning", f"year missing in DiVA (DBLP: {b.year})"))
    if b.doi and not d.doi:
        out.append(("warning", f"DOI missing in DiVA (DBLP: {b.doi})"))
    elif b.doi and d.doi and b.doi != d.doi:
        out.append(("warning", f"DOI differs — DBLP: {b.doi} | DiVA: {d.doi}"))
    # authors
    da = d.name_entries
    if b.authors and da:
        if not d.etal and len(b.authors) != len(da):
            out.append(("warning", f"number of authors differs — DBLP: {len(b.authors)} "
                                   f"| DiVA: {len(da)}"))
        mism = [f"#{k + 1} DBLP “{x}” vs DiVA “{y.name}”"
                for k, (x, y) in enumerate(zip(b.authors, da)) if not family_in(y.family, x)]
        if mism:
            all_present = all(any(family_in(y.family, x) for x in b.authors) for y in da)
            if all_present and len(b.authors) == len(da):
                out.append(("warning", "author order differs — DBLP: "
                            + ", ".join(b.authors) + " | DiVA: "
                            + "; ".join(y.name for y in da)))
            else:
                more = f" (+{len(mism) - 3} more)" if len(mism) > 3 else ""
                out.append(("warning", "author names differ: " + "; ".join(mism[:3]) + more))
    elif b.authors and not da:
        out.append(("warning", "no authors in DiVA record"))
    # pages (only for plain numeric DBLP page ranges)
    if b.start_page and d.start_page and (b.start_page != d.start_page or
                                          (b.end_page and d.end_page and b.end_page != d.end_page)):
        out.append(("note", f"pages differ — DBLP: {b.pages} | DiVA: {d.pages}"))
    elif b.start_page and b.end_page and not d.start_page:
        out.append(("note", f"pages missing in DiVA (DBLP: {b.pages})"))
    # type
    if d.ptype == "informal" and b.ptype != "informal":
        out.append(("warning", f"DiVA record is a manuscript/preprint ({d.raw_type}) but "
                               f"DBLP lists a published version ({b.raw_type}, {b.venue})"))
    elif d.ptype not in TYPE_COMPAT.get(b.ptype, {b.ptype}):
        out.append(("note", f"publication type differs — DBLP: {b.raw_type} "
                            f"| DiVA: {d.raw_type}"))
    return out


def check_orgs(d: Pub, spec: PersonSpec, required: list[RequiredOrg], scope: str):
    entries = d.name_entries
    if scope == "person":
        entries = [e for e in entries if is_person(e, spec)]
        if not entries:
            return None
    orgs = {norm_org(o) for e in entries for o in e.orgs}
    ids = {i for e in entries for i in e.org_ids}
    return [r.label for r in required if not (r.names & orgs or r.ids & ids)]


def find_duplicates(diva: list[Pub]) -> list[list[Pub]]:
    groups = defaultdict(list)
    for d in diva:
        groups[("doi", d.doi) if d.doi else ("t", title_key(d.title), d.ptype)].append(d)
    seen, dups = set(), []
    for g in groups.values():
        ids = tuple(sorted(p.key for p in g))
        if len(g) > 1 and ids not in seen:
            seen.add(ids)
            dups.append(g)
    return dups


# --------------------------------------------------------------------------
# Per-person processing
# --------------------------------------------------------------------------

@dataclasses.dataclass
class PersonResult:
    spec: PersonSpec
    dblp_total: int = 0
    dblp_skipped: Counter = dataclasses.field(default_factory=Counter)
    dblp_considered: int = 0
    diva_total: int = 0
    diva_ignored: list[Pub] = dataclasses.field(default_factory=list)
    diva_considered: int = 0
    matched: int = 0
    missing: list[Pub] = dataclasses.field(default_factory=list)
    issues: list[Issue] = dataclasses.field(default_factory=list)
    org_names: Counter = dataclasses.field(default_factory=Counter)
    error: str = ""


def process_person(spec: PersonSpec, settings: dict, required: list[RequiredOrg],
                   http: Http) -> PersonResult:
    res = PersonResult(spec)
    skip = set(settings["skip_dblp_types"])
    lo = max(settings["min_year"], spec.min_year)
    hi = min(settings["max_year"], spec.max_year)

    # ---- DBLP
    if spec.dblp_xml_file:
        raw = Path(spec.dblp_xml_file).read_bytes()
        problem = looks_like_dblp_xml(raw)
        if problem:
            raise ValueError(f"{spec.dblp_xml_file}: {problem}")
    else:
        raw = None
        failures = []
        for base in [settings["dblp_base_url"], *settings["dblp_mirrors"]]:
            try:
                raw = http.get(f"{base}/pid/{spec.dblp_pid}.xml", validate=looks_like_dblp_xml)
                break
            except (BadResponse, RuntimeError, urllib.error.HTTPError) as e:
                failures.append(e)
                print(f"  DBLP download failed from {base}: "
                      f"{getattr(e, 'problem', e)}", file=sys.stderr)
        if raw is None:
            bad = [e for e in failures if isinstance(e, BadResponse)]
            hint = ""
            if bad:
                dump = settings["debug_dir"] / f"dblp_response_{spec.slug}.html"
                dump.write_bytes(bad[-1].data)
                hint = f" Last response saved to {dump}."
            raise RuntimeError(
                f"could not download DBLP data for pid {spec.dblp_pid}.{hint} "
                f"Workaround: open https://dblp.org/pid/{spec.dblp_pid}.xml in a browser, "
                f"save it, and set dblp_xml_file for this person in the config.")
    def in_range(year):
        return year is None or lo <= year <= hi

    dblp_all = parse_dblp_xml(raw)
    res.dblp_total = len(dblp_all)
    # Entries outside the year range (or ignored) still take part in matching,
    # so that their DiVA counterparts are recognised, but are never reported.
    dblp, unreported = [], set()
    for b in dblp_all:
        if b.ptype in skip:
            res.dblp_skipped[b.ptype] += 1
            continue
        if b.key in spec.ignore_dblp_keys:
            res.dblp_skipped["ignored by config"] += 1
            unreported.add(b.key)
        elif not in_range(b.year):
            res.dblp_skipped["outside year range"] += 1
            unreported.add(b.key)
        dblp.append(b)
    res.dblp_considered = len(dblp) - len(unreported)

    # ---- DiVA
    if spec.diva_csv_file:
        raw = Path(spec.diva_csv_file).read_bytes()
    else:
        try:
            raw = http.get(diva_export_url(settings["diva_export_url"], spec),
                           validate=looks_like_csv)
        except BadResponse as e:
            dump = settings["debug_dir"] / f"diva_response_{spec.slug}.html"
            dump.write_bytes(e.data)
            raise RuntimeError(
                f"DiVA export failed: {e.problem}. Response saved to {dump}. "
                "Try setting diva_person_id, or export the list manually as "
                "'CSV all metadata version 2' and set diva_csv_file.") from None
    diva_all = parse_diva_csv(raw)
    res.diva_total = len(diva_all)
    diva = []
    for d in diva_all:
        # free-text searches also return records that merely mention the name
        if not spec.diva_person_id and not any(is_person(e, spec) for e in d.name_entries):
            res.diva_ignored.append(d)
            continue
        diva.append(d)

    # ---- compare
    pairs, missing, diva_only = match_pubs(dblp, diva, settings["title_similarity"])
    matched_with = {d.key: b for b, d in pairs}

    def diva_in_scope(d: Pub) -> bool:
        """Year range applies to DiVA records too (DBLP year if DiVA has none)."""
        if d.key in spec.ignore_diva_pids:
            return False
        year = d.year or (matched_with[d.key].year if d.key in matched_with else None)
        return in_range(year)

    scope = [d for d in diva if diva_in_scope(d)]
    res.diva_considered = len(scope)
    for d in scope:
        for e in d.name_entries:
            if is_person(e, spec):
                res.org_names.update(e.orgs)

    report_pairs = [(b, d) for b, d in pairs
                    if b.key not in spec.ignore_dblp_keys
                    and (b.key not in unreported or diva_in_scope(d))]
    res.matched = len(report_pairs)
    res.missing = sorted((b for b in missing if b.key not in unreported),
                         key=lambda p: (-(p.year or 0), p.title))
    for b in res.missing:
        res.issues.append(Issue(spec.name, "missing", "error", b.key, "", b.title,
                                f"{b.year} · {b.raw_type} · {b.venue}"
                                + (f" · doi:{b.doi}" if b.doi else "")))
    for b, d in report_pairs:
        for sev, msg in compare(b, d):
            res.issues.append(Issue(spec.name, "metadata", sev, b.key, d.key, b.title, msg))
    for d in scope:
        if spec.diva_person_id and not any(is_person(e, spec) for e in d.name_entries):
            res.issues.append(Issue(spec.name, "person", "warning", "", d.key, d.title,
                                    "person not recognised in DiVA author list "
                                    "(check diva_names in config)"))
        miss = check_orgs(d, spec, required, settings["org_scope"])
        if miss is None:
            res.issues.append(Issue(spec.name, "organisation", "error", "", d.key, d.title,
                                    "cannot check organisation: person not found in "
                                    "author list"))
        elif miss:
            res.issues.append(Issue(spec.name, "organisation", "error", "", d.key, d.title,
                                    "missing organisation: " + ", ".join(miss)))
    for d in diva_only:
        if diva_in_scope(d):
            res.issues.append(Issue(spec.name, "diva_only", "note", "", d.key, d.title,
                                    f"{d.year} · {d.raw_type} · not found on DBLP"))
    for g in find_duplicates(diva):
        if not any(diva_in_scope(d) for d in g):
            continue
        res.issues.append(Issue(spec.name, "duplicate", "warning", "",
                                ", ".join(p.key for p in g), g[0].title,
                                "possible duplicate DiVA records"))
    return res


# --------------------------------------------------------------------------
# Output
# --------------------------------------------------------------------------

CATEGORY_TITLES = [
    ("missing", "Missing in DiVA"),
    ("metadata", "Metadata inconsistencies"),
    ("organisation", "Organisation labels"),
    ("duplicate", "Possible duplicates in DiVA"),
    ("person", "Author identification problems"),
    ("diva_only", "In DiVA but not found on DBLP"),
]


def links(issue: Issue, settings: dict, md: bool) -> str:
    parts = []
    if issue.diva_pid:
        for pid in issue.diva_pid.split(", "):
            url = settings["diva_record_url"] + urllib.parse.quote(pid)
            parts.append(f"[{pid}]({url})" if md else pid)
    if issue.dblp_key:
        url = f"https://dblp.org/rec/{issue.dblp_key}"
        parts.append(f"[dblp]({url})" if md else issue.dblp_key)
    return " ".join(parts)


def summary_line(r: PersonResult) -> str:
    skipped = ", ".join(f"{v} {k}" for k, v in r.dblp_skipped.items())
    c = Counter(i.category for i in r.issues)
    return (f"DBLP {r.dblp_considered} considered of {r.dblp_total}"
            + (f" (skipped: {skipped})" if skipped else "")
            + f"; DiVA {r.diva_considered} records"
            + (f" ({len(r.diva_ignored)} search hits by others ignored)" if r.diva_ignored else "")
            + f"; matched {r.matched}; missing {c['missing']}; "
            f"metadata issues {c['metadata']}; org-label issues {c['organisation']}")


def write_markdown(results: list[PersonResult], settings: dict, path: Path):
    out = [f"# DiVA ↔ DBLP consistency report\n\nGenerated {time.strftime('%Y-%m-%d %H:%M')}\n"]
    for r in results:
        out.append(f"\n## {r.spec.name}\n")
        if r.error:
            out.append(f"**Error:** {r.error}\n")
            continue
        out.append(summary_line(r) + "\n")
        for cat, heading in CATEGORY_TITLES:
            items = [i for i in r.issues if i.category == cat]
            if not items:
                continue
            out.append(f"\n### {heading} ({len(items)})\n")
            if cat == "metadata":
                by_pair = defaultdict(list)
                for i in items:
                    by_pair[(i.dblp_key, i.diva_pid, i.title)].append(i)
                for (_, _, title), its in by_pair.items():
                    out.append(f"- **{title}** — {links(its[0], settings, True)}")
                    for i in sorted(its, key=lambda x: SEVERITY_ORDER[x.severity]):
                        out.append(f"  - {i.severity}: {i.detail}")
            else:
                for i in items:
                    out.append(f"- **{i.title}** — {i.detail} — {links(i, settings, True)}")
    path.write_text("\n".join(out) + "\n", encoding="utf-8")


def write_csv(results: list[PersonResult], settings: dict, path: Path):
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["person", "category", "severity", "title", "detail",
                    "dblp_key", "dblp_url", "diva_pid", "diva_url"])
        for r in results:
            for i in r.issues:
                w.writerow([i.person, i.category, i.severity, i.title, i.detail, i.dblp_key,
                            f"https://dblp.org/rec/{i.dblp_key}" if i.dblp_key else "",
                            i.diva_pid,
                            " ".join(settings["diva_record_url"] + p
                                     for p in i.diva_pid.split(", ")) if i.diva_pid else ""])


def print_console(r: PersonResult, settings: dict):
    print(f"\n=== {r.spec.name} ===")
    if r.error:
        print(f"  ERROR: {r.error}")
        return
    print("  " + summary_line(r))
    for cat, heading in CATEGORY_TITLES:
        items = [i for i in r.issues if i.category == cat]
        if not items:
            continue
        print(f"  -- {heading} ({len(items)})")
        for i in items:
            print(f"     [{i.severity}] {i.title[:90]}\n"
                  f"        {i.detail}\n        {links(i, settings, False)}")


def fetch_bibtex(r: PersonResult, http: Http, settings: dict, out_dir: Path):
    if not r.missing:
        return
    path = out_dir / f"missing_{r.spec.slug}.bib"
    chunks = []
    for b in r.missing:
        try:
            chunks.append(http.get(f"{settings['dblp_base_url']}/rec/{b.key}.bib",
                                   validate=lambda d: None if d.lstrip()[:1] == b"@"
                                   else "not a BibTeX entry")
                          .decode("utf-8").strip())
        except Exception as e:  # keep going, note the failure in the file
            chunks.append(f"% could not fetch {b.key}: {e}")
    path.write_text("\n\n".join(chunks) + "\n", encoding="utf-8")
    print(f"  BibTeX for {len(r.missing)} missing publications: {path}")


# --------------------------------------------------------------------------
# Config
# --------------------------------------------------------------------------

def load_config(path: Path):
    raw = path.read_bytes()
    if path.suffix.lower() == ".json":
        cfg = json.loads(raw)
    else:
        if tomllib is None:
            sys.exit("TOML config needs Python >= 3.11 (or use a .json config)")
        cfg = tomllib.loads(raw.decode("utf-8"))
    person_keys = {"name", "dblp_pid", "diva_person_id", "diva_query", "diva_names",
                   "diva_local_ids", "min_year", "max_year", "ignore_dblp_keys",
                   "ignore_diva_pids", "dblp_xml_file", "diva_csv_file"}
    allowed = {"settings": set(DEFAULT_SETTINGS), "required_org": {"label", "names", "ids"},
               "person": person_keys}
    for k, v in cfg.items():
        if k not in allowed:
            print(f"config warning: unknown top-level key '{k}' (ignored) – "
                  f"should it be under [settings] or [[person]]?", file=sys.stderr)
            continue
        for tbl in (v if isinstance(v, list) else [v]):
            for kk in set(tbl) - allowed[k]:
                print(f"config warning: unknown key '{kk}' in [{k}] (ignored)"
                      + (f" – '{kk}' belongs under [settings] or [[person]]"
                         if kk in DEFAULT_SETTINGS or kk in person_keys else ""),
                      file=sys.stderr)
    settings = dict(DEFAULT_SETTINGS)
    settings.update(cfg.get("settings", {}))
    required = [RequiredOrg(o["label"],
                            {norm_org(n) for n in o.get("names", [o["label"]])},
                            {str(i) for i in o.get("ids", [])})
                for o in cfg.get("required_org", DEFAULT_REQUIRED_ORGS)]
    persons = []
    for p in cfg.get("person", []):
        names = []
        for n in p.get("diva_names", []) or [p["name"]]:
            if "," in n:
                fam, giv = (x.strip() for x in n.split(",", 1))
            else:
                bits = n.split()
                fam, giv = bits[-1], " ".join(bits[:-1])
            names.append((fam, giv))
        persons.append(PersonSpec(
            name=p["name"], dblp_pid=p.get("dblp_pid", ""),
            diva_person_id=p.get("diva_person_id", ""),
            diva_query=p.get("diva_query", ""), diva_names=names,
            diva_local_ids=set(p.get("diva_local_ids", [])),
            min_year=p.get("min_year", 0), max_year=p.get("max_year", 9999),
            ignore_dblp_keys=set(p.get("ignore_dblp_keys", [])),
            ignore_diva_pids={x if x.startswith("diva2:") else f"diva2:{x}"
                              for x in p.get("ignore_diva_pids", [])},
            dblp_xml_file=p.get("dblp_xml_file", ""),
            diva_csv_file=p.get("diva_csv_file", "")))
    return settings, required, persons


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Compare DiVA publication lists with DBLP.")
    ap.add_argument("config", type=Path, help="TOML (or JSON) configuration file")
    ap.add_argument("--person", action="append", default=[],
                    help="only process this person (repeatable)")
    ap.add_argument("--out-dir", type=Path, default=Path("pubsync-report"))
    ap.add_argument("--bibtex", action="store_true",
                    help="fetch DBLP BibTeX for missing publications")
    ap.add_argument("--cache-dir", type=Path, default=Path(".pubsync-cache"),
                    help="cache downloads here (default .pubsync-cache)")
    ap.add_argument("--no-cache", action="store_true")
    ap.add_argument("--max-age", type=float, default=12, help="cache lifetime in hours")
    ap.add_argument("--refresh", action="store_true", help="ignore cached downloads")
    ap.add_argument("--list-orgs", action="store_true",
                    help="list the organisation names found on each person's "
                         "DiVA affiliations (to configure required_org)")
    ap.add_argument("--quiet", action="store_true", help="only print summaries")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args(argv)

    settings, required, persons = load_config(args.config)
    if args.person:
        wanted = {fold(p) for p in args.person}
        persons = [p for p in persons if fold(p.name) in wanted]
    if not persons:
        sys.exit("no persons to process")

    http = Http(settings["contact_email"], float(settings["request_delay_seconds"]),
                None if args.no_cache else args.cache_dir, args.max_age,
                args.refresh, args.verbose)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    settings["debug_dir"] = args.out_dir

    results = []
    for spec in persons:
        print(f"Processing {spec.name} …", file=sys.stderr)
        try:
            r = process_person(spec, settings, required, http)
        except Exception as e:
            r = PersonResult(spec, error=f"{type(e).__name__}: {e}")
        results.append(r)
        if args.list_orgs:
            print(f"\n=== {spec.name}: organisation names on own DiVA affiliations ===")
            for org, n in r.org_names.most_common():
                print(f"  {n:4d}  {org}")
            continue
        if args.quiet:
            print(f"{spec.name}: " + (r.error or summary_line(r)))
        else:
            print_console(r, settings)
        if args.bibtex and not r.error:
            fetch_bibtex(r, http, settings, args.out_dir)

    if not args.list_orgs:
        write_markdown(results, settings, args.out_dir / "report.md")
        write_csv(results, settings, args.out_dir / "issues.csv")
        print(f"\nReport: {args.out_dir / 'report.md'}\nIssues: {args.out_dir / 'issues.csv'}")
    return 1 if any(r.error for r in results) else 0


if __name__ == "__main__":
    sys.exit(main())
