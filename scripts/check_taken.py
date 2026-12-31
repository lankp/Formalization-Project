#!/usr/bin/env python3
"""The findings in the files taken from AxiomMath and in our own: two lists by file and kind that only shrink.

    python3 scripts/check_taken.py [--update]             against the two lists; exit 1 on a new finding
    python3 scripts/check_taken.py --folder DIR           every finding in the modules in DIR; exit 1 if there is one
    python3 scripts/check_taken.py … --table [PREFIX]     the findings by part and kind; with PREFIX by file below it
    python3 scripts/check_taken.py --self-test

The files are those with AxiomMath's notice, in `scripts/taken-baseline.tsv`, and the other modules of `library/`, in
`scripts/own-baseline.tsv`.  The first list holds the number of its files too, so none loses its notice unseen.  `--update`
writes both after a revision; it refuses a count above the old one.  The kinds, each a rule of `AGENTS.md`; `notice` and
`theorem-docstring` do not count in our own files:

* `notice`: no origin and licence at the head; `not-a-module`: no `module`; `module-docstring`: none after the imports;
* `file-length`: over 1 500 lines; `line-length`: a line over 100 characters that can be broken;
* `maxHeartbeats`, `maxRecDepth`, `backward-option`, `other-option`: occurrences of `set_option`, other than of a linter or `pp`;
* `linter-off`: `set_option linter.… false`;
* `erw`; `old-tactic`: `push_neg`, `by_contra!`, `omega`; `rfl-after-simp`: a line `rfl` after `simp` or `rw`;
* `long-proof`: a proof or a body over 30 lines;
* `docstring`: a definition, structure, class or inductive type without one; `theorem-docstring`: a theorem;
* `name-of-theorem`: the last part of the name is one word with a capital; `name-of-definition`: it has `_`; `number-in-name`: a
  tag or number of a source; `namespace-of-source`: `namespace Stacks…`;
* `declared-twice`: a public name that a file before it in the list declares too.  Lean keeps the one imported last.

The text is read, not Lean: a declaration begins at the start of a line, and names that Lean makes are not seen.
"""
import argparse
import collections
import contextlib
import io
import os
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASELINE, OWN = "scripts/taken-baseline.tsv", "scripts/own-baseline.tsv"
NOT_OWN = {"notice", "theorem-docstring"}
FILES = "files", "library"
MODIFIERS = r"(?:(?:private|protected|noncomputable|nonrec|scoped|local|partial|unsafe|public|meta)\s+)*"
DECLARATION = re.compile(r"((?:@\[[^\]]*\]\s*)*)(" + MODIFIERS + r")(theorem|lemma|def|abbrev|structure|class\s+inductive|"
                         r"class\s+abbrev|class|inductive|irreducible_def|instance|opaque|axiom)\b\s*"
                         r"(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃⟨|]*)")
DEFINES = {"def", "abbrev", "structure", "class", "inductive", "irreducible_def", "opaque"}
SOURCE_NUMBER = re.compile(r"(?:^|_)(?:tag|lemma|theorem|prop|proposition|cor|corollary|definition|remark)_?\d|"
                           r"(?:^|_|[a-z])0[0-9][0-9A-Z]{2}(?![0-9A-Za-z])|(?:^|_)[Tt]ag[0-9A-Z]{4}\b")
OPTIONS = [("maxHeartbeats", r"set_option\s+(?:synthInstance\.)?maxHeartbeats"), ("maxRecDepth", r"set_option\s+maxRecDepth"),
           ("backward-option", r"set_option\s+backward\."), ("linter-off", r"set_option\s+(?:weak\.)?linter\.\S+\s+false"),
           ("other-option", r"set_option\s+(?!(?:synthInstance\.)?maxHeartbeats|maxRecDepth|backward\.|(?:weak\.)?linter\.|pp\.)"),
           ("erw", r"\berw\b"), ("old-tactic", r"\bpush_neg\b|\bby_contra!|\bomega\b"),
           ("rfl-after-simp", r"\n[ \t]*(?:·[ \t]*)?(?:simp|rw|simp_rw|dsimp)\b[^\n]*\n[ \t]*rfl[ \t]*(?=\n)"),
           ("namespace-of-source", r"^namespace\s+Stacks\S*")]
OPTIONS = [(k, re.compile(p, re.M)) for k, p in OPTIONS]


def mask(text):
    """The text with comments and strings blank, line by line as before."""
    out, last, depth, pos = [], 0, 0, 0
    blank = lambda s: re.sub(r"[^\n]", " ", s)
    token = re.compile(r"/-|-/|--[^\n]*|\"(?:\\[\s\S]|[^\"\\])*\"")
    while m := token.search(text, pos):
        pos = m.end()
        if m[0] == "/-":
            if depth == 0:
                out.append(text[last:m.start()])
                last = m.start()
            depth += 1
        elif depth and m[0].startswith("--"):
            pos = m.start() + 2 if "-/" in m[0] else pos
            pos = m.start() + m[0].index("-/") if "-/" in m[0] else pos
        elif depth and m[0].startswith('"'):
            pos = m.start() + 1
        elif m[0] == "-/":
            if depth == 1:
                out.append(blank(text[last:m.end()]))
                last = m.end()
            depth = max(0, depth - 1)
        elif depth == 0:
            out += [text[last:m.start()], blank(m[0])]
            last = m.end()
    return "".join(out) + (blank(text[last:]) if depth else text[last:])


LOCAL = re.compile(r"(?:let|letI|have|haveI)(?![\w'.])")


def body_line(lines):
    """The number of the line of a command on which its body begins, or `None`; the `:=` of a `let` or `have` in the
    statement does not begin it."""
    depth = pending = 0
    for k, line in enumerate(lines):
        for i, c in enumerate(line):
            if c in "([{⦃⟨":
                depth += 1
            elif c in ")]}⦄⟩":
                depth -= 1
            elif depth:
                continue
            elif LOCAL.match(line, i) and (i == 0 or line[i - 1] == " "):
                pending += 1
            elif line.startswith(":=", i) and pending:
                pending -= 1
            elif (line.startswith(":=", i) or line.startswith("where", i) and line[:i].endswith(" ")
                  or c == "|" and i == line.index(line.lstrip()[:1])):
                return k
    return None


def findings(text):
    """The findings of one file, by kind; and its declarations as (kind, name, line)."""
    found, declared = collections.Counter(), []
    code = mask(text)
    head = text[:3000]
    if not re.match(r"/-\n(?:From|Added to) AxiomMath/Stacks ", head) or "Apache 2.0" not in head:
        found["notice"] += 1
    first = re.search(r"\S+", code)
    if not first or first[0] != "module":
        found["not-a-module"] += 1
    last = 0
    for m in re.finditer(r"^(?:public |meta |private )*import (?:all )?\S+.*$", code, re.M):
        last = m.end()
    if not text[last:].lstrip().startswith("/-!"):
        found["module-docstring"] += 1
    if text.count("\n") > 1500:
        found["file-length"] += 1
    found["line-length"] = sum(len(x) > 100 and " " in x.strip() and "http" not in x and "import " not in x[:20]
                               for x in text.split("\n"))
    for kind, pattern in OPTIONS:
        found[kind] = len(pattern.findall(code))
    lines, raw = code.split("\n"), text.split("\n")
    starts = [k for k, x in enumerate(lines) if x[:1].strip() and not x.startswith((")", "]", "}", "|", ":"))]
    documented = False
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        above = a - 1
        while above >= 0 and not raw[above].strip():
            above -= 1
        documented = above >= 0 and raw[above].rstrip().endswith("-/") and not lines[above].strip() and docstring(raw, above) \
            or documented and lines[prev].startswith("@[") and not DECLARATION.match("\n".join(lines[prev:a]))
        prev = a
        while b > a + 1 and not lines[b - 1].strip():
            b -= 1
        m = DECLARATION.match("\n".join(lines[a:b]))
        if not m:
            continue
        kind, name = m[3].split()[0], m[4]
        private = "private" in m[2]
        declared.append((kind, name, a + 1))
        if (k := body_line(lines[a:b])) is not None and b - a - k - 1 > 30 and kind not in ("structure", "class", "inductive"):
            found["long-proof"] += 1
        if not documented and not private and "to_additive" not in m[1]:
            if kind in DEFINES:
                found["docstring"] += 1
            elif kind in ("theorem", "lemma"):
                found["theorem-docstring"] += 1
        short = name.split(".")[-1].strip("«»")
        if kind in ("theorem", "lemma") and short:
            if short[:1].isupper() and "_" not in short:
                found["name-of-theorem"] += 1
        elif kind in ("def", "abbrev", "irreducible_def") and "_" in short.strip("_"):
            found["name-of-definition"] += 1
        if SOURCE_NUMBER.search(short):
            found["number-in-name"] += 1
    return +found, declared


def docstring(raw, k):
    """Whether the comment that ends on line `k` is a docstring."""
    while k >= 0 and "/-" not in raw[k]:
        k -= 1
    return k >= 0 and raw[k].lstrip().startswith("/--")


def rows_of(args):
    if args.folder:
        found = [os.path.relpath(os.path.join(d, f), args.folder) for d, _, fs in os.walk(args.folder) for f in fs
                 if f.endswith(".lean")]
        return args.folder, sorted(found)
    sys.path[:0] = [os.path.join(ROOT, "scripts")]
    from check_gates import taken_files
    return ROOT, sorted(taken_files())


def own_files(taken):
    """The modules of `library/` that are ours, without the root files and the list of the examples."""
    from check_gates import EXAMPLES, git_files, is_root, module
    return sorted({f for f in git_files() if f.startswith("library/") and f.endswith(".lean") and not is_root(module(f))}
                  - set(taken) - {EXAMPLES + ".lean"})


def count_of(root, files):
    """The findings of the files, by kind and file."""
    count, texts = collections.Counter(), {}
    for f in files:
        with open(os.path.join(root, f), encoding="utf8") as h:
            texts[f] = h.read()
        for kind, n in findings(texts[f])[0].items():
            count[kind, f] = n
    for f, n in twice(texts).items():
        count["declared-twice", f] = n
    return count


def compare(count, files, path, head, update):
    """The status of the findings against the list at `path`, which `update` writes; `head` is its first row."""
    base = collections.Counter()
    if os.path.exists(path):
        with open(path, encoding="utf8") as h:
            for line in h:
                kind, f, n = line.rstrip("\n").split("\t")
                base[kind, f] = int(n)
    before = base.pop(FILES, len(files))
    if before != len(files):
        print(f"library: {len(files)} files with AxiomMath's notice, in the list {before}; after a removal: --update")
    worse = [x for x in sorted(count) if count[x] > base[x]] if os.path.exists(path) or not update else []
    better = sum(count[x] < n for x, n in base.items())
    for kind, f in worse:
        print(f"{f}: {kind}: {count[kind, f]}, in the list {base[kind, f]}")
    print(f"check_taken: {len(worse)} new finding(s), {better} count(s) below {os.path.basename(path)}, "
          f"{sum(count.values())} in {len(files)} files")
    if update and not worse:
        with open(path, "w", encoding="utf8") as h:
            h.writelines(head)
            h.writelines(f"{kind}\t{f}\t{n}\n" for (kind, f), n in sorted(count.items(), key=lambda x: (x[0][1], x[0][0])))
        return 0
    return bool(worse) or before != len(files)


def twice(texts):
    """How many public names of each file an earlier one declares too."""
    sys.path[:0] = [os.path.join(ROOT, "scripts"), os.path.join(os.path.dirname(ROOT), "scripts")]
    from check_names import declarations, mask_comments
    first, found = {}, collections.Counter()
    for f, text in texts.items():
        for name in {name for _, name, private, _ in declarations(mask_comments(text)) if not private}:
            if first.setdefault(name, f) != f:
                found[f] += 1
    return found


def table(count, prefix, place):
    """The findings by part and kind, or by file."""
    key = (lambda f: place.get(f, f).removeprefix("library/").split("/")[0]) if prefix is None else lambda f: place.get(f, f)
    total, files, parts = collections.Counter(), collections.defaultdict(set), []
    for (kind, f), n in count.items():
        if prefix is None or place.get(f, f).startswith(prefix):
            total[kind, key(f)] += n
            files[kind].add(f)
            if key(f) not in parts:
                parts.append(key(f))
    parts = sorted(parts)
    kinds = sorted(files, key=lambda k: -len(files[k]))
    out = ["| kind | " + " | ".join(parts) + " | all | files |", "|---" * (len(parts) + 3) + "|"]
    for k in kinds:
        ns = [total[k, p] for p in parts]
        out.append(f"| `{k}` | " + " | ".join(f"{n:,}".replace(",", " ") for n in ns + [sum(ns), len(files[k])]) + " |")
    return "\n".join(out)


def self_test():
    text = ("/-\nFrom AxiomMath/Stacks (X): X\nReleased under Apache 2.0 license.\n-/\nmodule\n\npublic import Mathlib.A\n\n/-! # T -/\n\n"
            "set_option maxHeartbeats 400000 in\n/-- A \"doc\" -- with set_option maxHeartbeats. -/\ntheorem a_b : 1 = 1 := by\n"
            "  erw [x]\n\n@[simp]\ntheorem Bad (h : 1 = 1) :\n    1 = 1 := by\n" + "  skip\n" * 31 +
            "\ndef snake_case : ℕ := 1\n\n/-- D. -/\n@[expose]\ndef good : ℕ := 1\n\nlemma foo_tag_01AB : True := by\n  simp\n  rfl\n"
            "-- erw\n/- a /- set_option maxRecDepth 3 -/ erw -/\n")
    found, declared = findings(text)
    want = {"maxHeartbeats": 1, "erw": 1, "theorem-docstring": 2, "name-of-theorem": 1, "long-proof": 1, "docstring": 1,
            "name-of-definition": 1, "number-in-name": 1, "rfl-after-simp": 1}
    assert dict(found) == want, (dict(found), want)
    assert [x[1] for x in declared] == ["a_b", "Bad", "snake_case", "good", "foo_tag_01AB"]
    assert dict(findings("import A\ntheorem a_b : True := x\n")[0]) == {
        "notice": 1, "not-a-module": 1, "module-docstring": 1, "theorem-docstring": 1}
    assert body_line(["theorem a :", "    let x := 1", "    have : P := h", "    x = 1 := by", "  rfl"]) == 3
    assert body_line(["theorem a_let (h : let y := 1; y = 1) :", "    P := h"]) == 1
    assert [findings(x * 101)[0]["line-length"] for x in ("a", "a ")] == [0, 1]
    one = "namespace A\n\ntheorem b : True := x\n\nprivate theorem c : True := x\n\nend A\n"
    assert twice({"1": one, "2": one, "3": "theorem b : True := x\n"}) == {"2": 1}
    clean = ("/-\nFrom AxiomMath/Stacks (X): X\nReleased under Apache 2.0 license.\n-/\nmodule\n\npublic import Mathlib.A\n\n/-! # T -/\n\n"
             "/-- D. -/\ntheorem a_b : 1 = 1 := by\n  %s [x]\n")
    with tempfile.TemporaryDirectory() as folder:
        for tactic, status, line in ("rw", 0, "0 finding(s) in 1 files"), ("erw", 1, "library/A/B.lean: erw: 1"):
            os.makedirs(os.path.join(folder, "library/A"), exist_ok=True)
            with open(os.path.join(folder, "library/A/B.lean"), "w", encoding="utf8") as h:
                h.write(clean % tactic)
            with contextlib.redirect_stdout(io.StringIO()) as out:
                assert main(["--folder", folder]) == status, (tactic, out.getvalue())
            assert line in out.getvalue(), out.getvalue()
        with contextlib.redirect_stdout(io.StringIO()) as out:
            main(["--folder", os.path.join(folder, "library/A"), "--table"])
        assert "| kind | B.lean |" in out.getvalue(), out.getvalue()
        path, one = os.path.join(folder, "list.tsv"), collections.Counter({("erw", "library/a.lean"): 1})
        for count, update, status in ((one, True, 0), (one, False, 0), (one + one, False, 1), (one + one, True, 1),
                                      (collections.Counter(), True, 0), (one, False, 1)):
            with contextlib.redirect_stdout(io.StringIO()):
                assert compare(count, ["library/a.lean"], path, "", update) == status, (count, update)
        with open(path, encoding="utf8") as h:
            assert not h.read()
    print("check_taken self-test: ok")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--folder")
    parser.add_argument("--places", help="a table module, place: the parts of the files of --folder")
    parser.add_argument("--table", nargs="?", const="", metavar="PREFIX")
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    root, files = rows_of(args)
    count, place = count_of(root, files), {}
    if args.places:
        with open(args.places, encoding="utf8") as f:
            place = {m.replace(".", "/") + ".lean": p for m, p in (line.split("\t")[:2] for line in f)}
    if args.table is not None:
        print(table(count, args.table or None, place))
        return 0
    if args.folder:
        for kind, f in sorted(count, key=lambda x: (x[1], x[0])):
            print(f"{f}: {kind}: {count[kind, f]}")
        print(f"check_taken: {sum(count.values())} finding(s) in {len(files)} files")
        return bool(count)
    ours = own_files(files)
    own = collections.Counter({x: n for x, n in count_of(root, ours).items() if x[0] not in NOT_OWN})
    status = [compare(count, files, os.path.join(ROOT, BASELINE), "\t".join(FILES) + f"\t{len(files)}\n", args.update),
              compare(own, ours, os.path.join(ROOT, OWN), "", args.update)]
    return int(any(status))


if __name__ == "__main__":
    sys.exit(main())
