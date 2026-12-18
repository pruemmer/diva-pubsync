# A simple (vibe-coded) script for synchronizing DiVA ("Digitala Vetenskapliga Arkivet") with DBLP

The script compares DiVA entries with DBLP entries, lists the publication that appear only in one of the two indexes, and identifies inconsistent meta-data.

To get started, you first have to configure the `persons.toml` file; the default configuration applies to Uppsala University.

Standard use cases are then:
```
python3 pubsync.py persons.toml                 # all persons
python3 pubsync.py persons.toml --person "Philipp Rümmer" --bibtex
python3 pubsync.py persons.toml --list-orgs     # show the organisation names DiVA uses
```

Since DBLP prevents download through a Python script, this data currently has to be downloaded manually and stored in the XML file specified by `dblp_xml_file`.
