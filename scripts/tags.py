#!/usr/bin/env python3
"""Tags of the built libraries against the labels of the sources (AGENTS.md, principle 7).

    scripts/tags.py [--libs L1,L2] [--tags-file F] [--all-kinds] [--table [OUT]]
    scripts/tags.py --self-test

A result of a source is tagged on its declaration with `@[paper KEY "label"]`, optionally with a
third string (`library/Preliminaries/Tags/Attribute.lean`).  This script

* reads the registry `sources.toml` (one table per key);
* reads the tags: for each root that is built (`DerivedCategoriesAndAlgebraicGeometry`, `DerivedCategoriesAndAlgebraicGeometrySpaces`,
  `DerivedCategoriesAndAlgebraicGeometryFull`; `--libs` chooses) it runs `test/Tags<tier>.lean`
  (`Tags.lean`, `TagsSpaces.lean`, `TagsFull.lean`), which imports the root and runs
  `#paper_tags`; `--tags-file F` reads that output from a file instead;
* reads, for each source with its TeX in this repository (`tex` in `sources.toml`), its numbered
  results with their numbers, labels and the labels of their items, computed from the TeX by
  `scripts/source_table.py` (numbers are computed, never typed);

and reports

1. tags whose key is not in `sources.toml`;
2. tags whose label is not, in the source's TeX, the label of a numbered result or of an
   item of one, or the number of a numbered result that has no label and no labelled item;
3. two declarations that both carry the statement as printed of the same tag and part;
4. numbered results without a declaration that carries the statement as printed;
5. numbered results that have no label and no labelled item, and no tag by their number;

4 and 5 are not reported for a source whose formalization is planned
(`formalization = "planned"` in `sources.toml`).  When not all three roots are read, a result of 5 whose tag stands in the
text of `library/`, so in a module that is not loaded, is counted apart and is not a failure.  For a source in progress
(`formalization = "in progress"`) the results of 4 are listed as open and are not a failure:
they are the rows of `results/TODO.md`.

**Statement as printed.**  A tag without third string, or with a third string in parentheses
(`"(2)"`: a part of the statement), marks the declaration that carries the statement as
printed.  Any other third string (`"general form"`, `"for functors"`) marks a variant; variants
are listed in the table and are not counted in 3 and 4.  An item label of an enumeration inside
a result (`\\item \\label[lemma]{lem:foo2}`) is the tag of that item: a result all of whose
labelled items are tagged, or whose own label is tagged, is covered.  A result with no label and
no labelled item is tagged by its number (`@[paper LP26 "5.2"]`).

**Kinds.**  By default 4 and 5 concern theorems, propositions, lemmas, corollaries, definitions
and lemma-definitions; `--all-kinds` includes remarks, examples, setups and the other numbered
environments.

`--table` writes the Markdown table of the tags (source, number, label, declarations) to OUT, or
to the standard output: the table that is to replace the hand-kept part of `results/COVERAGE.md`.

Exit status: 0 no problem; 1 problems (they are printed, with their counts); 2 usage or input
error.
"""
import os
import re
import subprocess
import sys
import tomllib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # also under `python3 -I`
from check_names import mask_comments
from source_table import InputError, SELF_TEX, labels as result_labels
from source_table import self_test as source_table_self_test, tex_results

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ["DerivedCategoriesAndAlgebraicGeometry", "DerivedCategoriesAndAlgebraicGeometrySpaces", "DerivedCategoriesAndAlgebraicGeometryFull"]
FIELDS = ["authors", "title", "arxiv", "doi", "zbmath", "version"]
RESULT_KINDS = {"theorem", "proposition", "lemma", "corollary", "definition", "lemma-definition",
                "equation"}

TAG_TEXT = re.compile(r'[\[,]\s*paper\s+(\w+)\s+"([^"]*)"(?:\s+"([^"]*)")?')


# --------------------------------------------------------------------------- sources.toml

def load_sources(text):
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError as error:
        raise InputError(f"sources.toml: {error}")
    for key, table in data.items():
        if not isinstance(table, dict):
            raise InputError(f"sources.toml: `{key}` is not a table")
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", key):
            raise InputError(f"sources.toml: the key `{key}` is not letters and digits")
        for field in FIELDS:
            if field not in table:
                raise InputError(f"sources.toml: [{key}] has no `{field}`")
        if not isinstance(table["authors"], list) or not table["authors"]:
            raise InputError(f"sources.toml: [{key}] `authors` is a non-empty list of names")
    return data


def in_progress(source):
    """Is the formalization of the source under way (`formalization = "in progress"`)?"""
    return source.get("formalization") == "in progress"


def split_open(sources, untagged):
    """The untagged results of the sources in progress, and the others."""
    still_open = [item for item in untagged
                  if in_progress(sources.get(item.split(" ", 1)[0], {}))]
    return still_open, [item for item in untagged if item not in still_open]


def planned(source):
    """Is the source not being formalized (`formalization = "planned"` or `"cited"`)?"""
    return source.get("formalization") in ("planned", "cited")


# --------------------------------------------------------------------------- tags

class Tag:
    def __init__(self, key, label, part, decl):
        self.key, self.label, self.part, self.decl = key, label, part, decl

    def primary(self):
        """Does the declaration carry the statement as printed (of the result or of a part)?"""
        return self.part == "-" or bool(re.fullmatch(r"\(.*\)", self.part))

    def ident(self):
        return (self.key, self.label, self.part, self.decl)


def parse_tags(output):
    """The tags in the output of `#paper_tags`."""
    tags, lines, i = [], output.split("\n"), 0
    found = False
    while i < len(lines):
        m = re.search(r"paper tags: (\d+)\s*$", lines[i])
        i += 1
        if not m:
            continue
        found = True
        for _ in range(int(m.group(1))):
            while i < len(lines) and lines[i].startswith("  | "):
                i += 1
            fields = lines[i].split("\t") if i < len(lines) else []
            if len(fields) != 4:
                raise InputError(f"output of #paper_tags: line {i + 1} is not a tag")
            tags.append(Tag(*fields))
            i += 1
    if not found:
        raise InputError("no output of #paper_tags found")
    if not tags:
        raise InputError("#paper_tags lists no tag")
    return tags


def built(lib):
    return os.path.exists(os.path.join(ROOT, ".lake", "build", "lib", "lean", lib + ".olean"))


def run_tags(lib):
    path = os.path.join("test", "Tags" + lib[len("DerivedCategoriesAndAlgebraicGeometry"):] + ".lean")
    if not os.path.exists(os.path.join(ROOT, path)):
        raise InputError(f"{path} does not exist")
    run = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
    if run.returncode != 0:
        raise InputError(f"`lake env lean {path}` failed:\n{run.stdout}{run.stderr}")
    return parse_tags(run.stdout)


# --------------------------------------------------------------------------- the checks

def tag_rows(r):
    """The tags of a numbered result: its label, or its number when it has no label and no labelled
    item, and the labels of its items, each with the part it names."""
    rows = [(r.label, "")] if r.label else [] if r.items else [(r.number, "")]
    return rows + [(label, " " + part) for label, part in r.items.items()]


def check(sources, tags, tables, all_kinds=False):
    """`tables` maps a key to `(results, labels)`.  Returns the five lists of problems."""
    unknown, no_label, twice, untagged, unlabelled = [], [], [], [], []
    seen = {}
    covered = {}  # key -> set of labels (of results and of items) with a primary declaration
    for tag in tags:
        if tag.key not in sources:
            unknown.append(f"{tag.key}:{tag.label} on {tag.decl}: the key `{tag.key}` is not in "
                           "sources.toml")
            continue
        if tag.key in tables:
            results, labels = tables[tag.key]
            if tag.label not in labels and not any(
                    tag.label == r.number and not r.label and not r.items for r in results):
                no_label.append(f"{tag.key}:{tag.label} on {tag.decl}: no numbered result of the "
                                "source, or item of one, has this label")
                continue
        if tag.primary():
            other = seen.setdefault((tag.key, tag.label, tag.part), tag.decl)
            if other != tag.decl:
                part = "" if tag.part == "-" else " " + tag.part
                twice.append(f"{tag.key}:{tag.label}{part}: {other} and {tag.decl}")
            covered.setdefault(tag.key, set()).add(tag.label)
    for key, (results, _) in tables.items():
        if planned(sources.get(key, {})):
            continue
        have = covered.get(key, set())
        for r in results:
            if not all_kinds and r.kind not in RESULT_KINDS:
                continue
            if r.label is None and not r.items:
                if r.number not in have:
                    unlabelled.append(f"{key} {r.name()}")
            elif not (r.label in have or (r.items and all(l in have for l in r.items))):
                missing = [f"{l} {p}" for l, p in r.items.items() if l not in have]
                detail = r.label or ""
                if r.items and missing and (r.label is None or len(missing) < len(r.items)):
                    detail = (detail + "; items without declaration: " + ", ".join(missing)
                              ).lstrip("; ")
                untagged.append(f"{key} {r.name()}: {detail}")
    return unknown, no_label, twice, untagged, unlabelled


def tagged_in_text(texts):
    """The pairs `(key, label)` that a tag of the statement as printed names in the Lean `texts`."""
    found = set()
    for text in texts:
        tags = list(TAG_TEXT.finditer(text))
        code = mask_comments(text) if tags else ""  # of the same length as `text`
        for m in tags:
            key, label, part = m.groups()
            if code[m.start()] != " " and Tag(key, label, part or "-", "").primary():
                found.add((key, label))
    return found


def split_not_loaded(unlabelled, in_text):
    """The `unlabelled` results whose tag stands in the text, and the others."""
    def tagged(item):
        words = item.split()
        return (words[0], words[-1]) in in_text
    return [i for i in unlabelled if tagged(i)], [i for i in unlabelled if not tagged(i)]


def library_texts():
    for folder, _, names in os.walk(os.path.join(ROOT, "library")):
        for name in names:
            if name.endswith(".lean"):
                with open(os.path.join(folder, name), encoding="utf-8") as f:
                    yield f.read()


def table(sources, tags, tables):
    """The Markdown table of the tags."""
    out = ["| Source | Result | Tag | Declarations |", "|---|---|---|---|"]

    def cell(found):
        primary = [t for t in found if t.primary()]
        variants = [t for t in found if not t.primary()]
        parts = [f"`{t.decl}`" + ("" if t.part == "-" else f" {t.part}") for t in primary]
        parts += [f"`{t.decl}` ({t.part})" for t in variants]
        return "; ".join(parts)

    for key in sources:
        mine = [t for t in tags if t.key == key]
        if key in tables:
            for r in tables[key][0]:
                for label, part in tag_rows(r):
                    found = sorted((t for t in mine if t.label == label), key=Tag.ident)
                    if found:
                        out.append(f"| {key} | {r.name()}{part} | `{key}:{label}` | "
                                   f"{cell(found)} |")
        else:
            for label in sorted({t.label for t in mine}):
                found = sorted((t for t in mine if t.label == label), key=Tag.ident)
                out.append(f"| {key} | {label} | `{key}:{label}` | {cell(found)} |")
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------- self-test

def self_test():
    failures = 0

    def expect(name, got, want):
        nonlocal failures
        if got != want:
            failures += 1
            print(f"FAIL {name}: got {got!r}, expected {want!r}")

    failures += source_table_self_test()
    results = tex_results(SELF_TEX)
    labels = result_labels(results)
    expect("comment", "thm:commented" in labels, False)
    expect("equation label", "eq:one" not in labels and results[0].label == "thm:a", True)
    sources = load_sources('[P]\nauthors = ["A"]\ntitle = "T"\narxiv = ""\ndoi = ""\n'
                           'zbmath = ""\nversion = ""\ntex = "x.tex"\n'
                           '[Q]\nauthors = ["B"]\ntitle = "U"\narxiv = ""\ndoi = ""\n'
                           'zbmath = ""\nversion = ""\n')
    tables = {"P": (results, labels)}
    out = ("x.lean:1:0: info: paper tags: 7\n"
           "P\tdef:d\t-\tN.d\nP\tlem:b1\t-\tN.b1\nP\tlem:c\t(1)\tN.c1\n"
           "P\tlem:c\tgeneral form\tN.cg\nP\tthm:a\t-\tN.a\n  | docstring\n"
           "P\tthm:a\tfor rings\tN.a'\nQ\t2.10\t-\tN.q\n")
    tags = parse_tags(out)
    expect("parse", [t.ident() for t in tags][:2],
           [("P", "def:d", "-", "N.d"), ("P", "lem:b1", "-", "N.b1")])
    expect("clean", check(sources, tags, tables),
           ([], [], [], ["P Lemma 2.1: items without declaration: lem:b2 (2)",
                         "P Equation (2): def:e"],
            ["P Lemma 2.3"]))
    planned_sources = dict(sources, P=dict(sources["P"], formalization="planned"))
    expect("planned", check(planned_sources, tags, tables)[3:], ([], []))
    progress_sources = dict(sources, P=dict(sources["P"], formalization="in progress"))
    expect("in progress", split_open(progress_sources, check(progress_sources, tags, tables)[3]),
           (["P Lemma 2.1: items without declaration: lem:b2 (2)", "P Equation (2): def:e"], []))
    expect("not in progress", split_open(sources, check(sources, tags, tables)[3])[0], [])
    expect("all kinds", check(sources, tags, tables, True)[3],
           ["P Remark 1.2: rem:r", "P Lemma 2.1: items without declaration: lem:b2 (2)",
            "P Equation (2): def:e"])
    bad = tags + [Tag("R", "x", "-", "N.r"), Tag("P", "lem:zzz", "-", "N.z"),
                  Tag("P", "eq:one", "-", "N.e"), Tag("P", "thm:a", "-", "N.a2"),
                  Tag("P", "lem:c", "general form", "N.cg2")]
    unknown, no_label, twice, _, _ = check(sources, bad, tables)
    expect("unknown key", len(unknown), 1)
    expect("no label", [s.split(" on ")[0] for s in no_label], ["P:lem:zzz", "P:eq:one"])
    expect("twice", twice, ["P:thm:a: N.a and N.a2"])
    rows = table(sources, tags, tables).split("\n")
    expect("table", rows[2:5],
           ["| P | Theorem 1.1 | `P:thm:a` | `N.a`; `N.a'` (for rings) |",
            "| P | Lemma 2.1 (1) | `P:lem:b1` | `N.b1` |",
            "| P | Lemma 2.2 | `P:lem:c` | `N.c1` (1); `N.cg` (general form) |"])
    expect("table, no source table", rows[-2], "| Q | 2.10 | `Q:2.10` | `N.q` |")
    numbered = tags + [Tag("P", "2.3", "-", "N.l23")]
    expect("tag by number", check(sources, numbered, tables)[1:5:3], ([], []))
    expect("table, tag by number", "| P | Lemma 2.3 | `P:2.3` | `N.l23` |"
           in table(sources, numbered, tables).split("\n"), True)
    in_text = tagged_in_text(['@[simp, paper P "2.3" "(1)"]\ndef a := 1\n', '/-- `@[paper P "2.4"]` -/\n',
                              '@[paper P "2.5" "general form"]\ndef b := 1\n'])
    expect("tags in the text", in_text, {("P", "2.3")})
    expect("not loaded", split_not_loaded(["P Lemma 2.3", "P Lemma 2.4"], in_text),
           (["P Lemma 2.3"], ["P Lemma 2.4"]))
    for name, text in [("bad toml", "[P]\nauthors = []\n"), ("missing field", '[P]\ntitle = "T"\n')]:
        try:
            load_sources(text)
            expect(name, "accepted", "InputError")
        except InputError:
            pass
    for name, text in [("no output", "x.lean:1:0: info: other\n"), ("no tag", "paper tags: 0\n"),
                       ("tags cut off", "paper tags: 2\nP\tdef:d\t-\tN.d\n")]:
        try:
            parse_tags(text)
            expect(name, "accepted", "InputError")
        except InputError:
            pass
    cases = 19
    print(f"tags --self-test: {cases - failures}/{cases} cases pass")
    return 1 if failures else 0


# --------------------------------------------------------------------------- main

def main(argv):
    args = argv[1:]
    if args == ["--self-test"]:
        return self_test()
    libs, tags_file, all_kinds, want_table, out = None, None, False, False, None
    try:
        while args:
            arg = args.pop(0)
            if arg == "--libs":
                libs = args.pop(0).split(",")
            elif arg == "--tags-file":
                tags_file = args.pop(0)
            elif arg == "--all-kinds":
                all_kinds = True
            elif arg == "--table":
                want_table = True
                if args and not args[0].startswith("--"):
                    out = args.pop(0)
            else:
                raise IndexError
    except IndexError:
        print(__doc__)
        return 2
    try:
        with open(os.path.join(ROOT, "sources.toml"), encoding="utf-8") as f:
            sources = load_sources(f.read())
        tables = {}
        for key, source in sources.items():
            if source.get("tex"):
                with open(os.path.join(ROOT, source["tex"]), encoding="utf-8") as f:
                    try:
                        results = tex_results(f.read())
                    except InputError as error:
                        raise InputError(f"{source['tex']}: {error}")
                if not results:
                    raise InputError(f"{source['tex']}: no numbered result was found")
                tables[key] = (results, result_labels(results))
        if not tables:
            raise InputError("sources.toml: no source has its TeX here")
        if tags_file:
            with open(tags_file, encoding="utf-8") as f:
                tags = parse_tags(f.read())
            read = [tags_file]
        else:
            read = libs if libs is not None else [lib for lib in LIBS if built(lib)]
            if not read:
                raise InputError("no library is built")
            tags = [tag for lib in read for tag in run_tags(lib)]
    except (InputError, OSError) as error:
        print(f"tags: {error}")
        return 2
    tags = list({tag.ident(): tag for tag in tags}.values())
    tags.sort(key=Tag.ident)
    if want_table:
        text = table(sources, tags, tables)
        if out:
            with open(out, "w", encoding="utf-8") as f:
                f.write(text)
        else:
            sys.stdout.write(text)
    problems = list(check(sources, tags, tables, all_kinds))
    still_open, problems[3] = split_open(sources, problems[3])
    not_loaded = []
    if problems[4] and not tags_file and set(read) != set(LIBS):
        not_loaded, problems[4] = split_not_loaded(problems[4], tagged_in_text(library_texts()))
    titles = ["tags whose key is not in sources.toml",
              "tags whose label is not the label of a numbered result",
              "two declarations with the statement as printed",
              "numbered results without a declaration",
              "numbered results without a label (cannot be tagged)"]
    report = sys.stderr if want_table and not out else sys.stdout
    for title, items in zip(titles, problems):
        if items:
            print(f"{title} ({len(items)}):", file=report)
            for item in items:
                print(f"  {item}", file=report)
    if still_open:
        print(f"open results of the sources in progress ({len(still_open)}):", file=report)
        for item in still_open:
            print(f"  {item}", file=report)
    if not_loaded:
        print(f"numbered results without a label, tagged in a module that is not loaded ({len(not_loaded)}):",
              file=report)
        for item in not_loaded:
            print(f"  {item}", file=report)
    numbered = sum(len(results) for results, _ in tables.values())
    print(f"tags: {len(tags)} tag(s) from {', '.join(read)}; {len(sources)} source(s), "
          f"{numbered} numbered result(s) in {len(tables)} TeX source(s); "
          + ", ".join(f"{len(items)} {word}" for word, items in
                      zip(["unknown key", "bad label", "duplicate", "untagged", "unlabelled"],
                          problems)) + f", {len(still_open)} open, "
          f"{len(not_loaded)} not loaded", file=report)
    return 1 if any(problems) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
