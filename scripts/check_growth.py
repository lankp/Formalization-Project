#!/usr/bin/env python3
"""What a change may not add to a Lean file: the tree against an earlier commit, by file and kind.

    python3 scripts/check_growth.py [--base COMMIT] [--list]
    python3 scripts/check_growth.py --self-test

COMMIT is `origin/main` unless given; a branch behind it takes it in first.  A finding is a count that grows in a file,
or that is not zero in a new one; a moved file is compared with its origin (git's renames), and a line that goes from
another file at the same time is moved, not new.  There is no list of exceptions: the earlier commit is the measure.
`--list` prints the places of a finding that the earlier file does not have.  Comments and strings do not count.  The
kinds, each a rule of `AGENTS.md`:

* `change`: the tactic;
* `show-from-rfl`: a term `show … from rfl` or `show … by rfl`, and `(rfl : …)` in the list of a `rw` or `simp`;
* `local-instance`: `local instance`, and `attribute [local instance …]` and `[-instance]` once for each name;
* `instance-in-statement`: `letI`, `haveI`, or a `let` or `have` without a name in a statement; it is printed and does not
  fail, since a statement may need one: the reader of the difference judges it;
* `explicit-application`: `@f …` with an argument.  The text does not tell whether one is an instance; a named argument
  `(x := …)` serves for the others;
* `rfl-after-simp`: `rfl` or `exact rfl` after `simp`, `simp_all`, `rw` or `erw`, on the next line or after `;` or `<;>`.

Not here: `erw` and proofs over 30 lines, which `scripts/check_taken.py` finds in `library/`; a tactic `show` that
changes the goal, which the text does not tell and Mathlib's `linter.style.show` reports in the build; `(rfl : …)`
elsewhere, mostly a plain argument; `scoped instance`.
Exit 1 if there is a finding, 2 if git does not have the earlier commit.
"""
import argparse
import collections
import contextlib
import io
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "scripts")]
from check_taken import DECLARATION, body_line, mask  # noqa: E402

WORD = r"(?<![\w.'«@])%s(?![\w'.!?»])"
CHANGE = re.compile(WORD % "change")
RFL = r"\(?(?:(?:Iff\.|HEq\.)?rfl|Eq\.refl)(?![\w.'])"
SHOW = re.compile(WORD % "show" + r"(?:(?!" + WORD % "(?:show|from|by)" + r"|:=)[\s\S]){1,600}?" + WORD % "(?:from|by)" +
                  r"\s+(?:by\s+)?(?:exact\s+)?" + RFL + "|" +
                  WORD % "(?:e?rw|simp|simp_rw|dsimp)" + r"[^\n]*[\[,]\s*(?:←\s*)?\(rfl\s*:")
LOCAL = re.compile(r"attribute\s*\[(?:local instance|-instance)[^\]]*\]((?:[ \t]+[^\s]+|\n[ \t]+[^\s]+)*)|" +
                   WORD % r"local\s+instance")
IN_STATEMENT = re.compile(WORD % "(?:letI|haveI)" + "|" + WORD % "(?:let|have)" + r"\s*(?:_\s*)?:")
APPLIED = re.compile(r"(?<![\w@'.])(?<!(?<!<)\| )@[^\W\d][\w.'!?]*(?:\.\{[^}]*\})?\s+(?=[\w(⟨‹{·⊤⊥∅↑↥⇑@\[]|<\|)"
                     r"(?!(?:from|by|at|with|then|else|in|do|using|where)\b)")
# What stands before `@f` when it is itself an argument, and so takes none: a word that is no keyword, or a bracket.
ARGUMENT = re.compile(r"(?:[\w.'!?₀-₉]|[)\]}⟩])[ \t]+$")
KEYWORD = re.compile(r"(?<![\w.'])(?:exact|refine|refine'|apply|from|by|at|with|then|else|if|in|do|have|let|show|return|"
                     r"calc|using|rw|simp|simpa|convert|convert_to|where|change|rcases|cases|match|induction|use|unfold|"
                     r"specialize|apply_fun)[ \t]+$")
SIMP = r"(?:simp|simp_rw|simp_all|dsimp|rw|erw)(?![\w'.])"
SIMP_LINE = re.compile(r"[ \t]*(?:· *)*(?=" + SIMP + ")")
SIMP_THEN = re.compile(r"(?<![\w.'«@])" + SIMP + r"(?:[^;\n\[]|\[(?:[^\[\];]|\[[^\[\];]*\])*\])*?(?:;|<;>\s*\[?)\s*"
                       r"(?=(?:exact\s+)?" + RFL + ")")
RFL_LINE = re.compile(r"(?:exact\s+)?" + RFL)


def takes_argument(code, m):
    """Whether what follows the match `@f ` is its argument: `@f` is none itself, and a next line is indented further."""
    before = code[code.rfind("\n", 0, m.start()) + 1:m.start()]
    if ARGUMENT.search(before) and not KEYWORD.search(before):
        return False
    return "\n" not in m[0] or len(m[0]) - m[0].rindex("\n") - 1 > len(before) - len(before.lstrip())


# The kinds that are printed for the reader of the difference and do not fail.
FOR_THE_READER = {"instance-in-statement"}


def rfl_after_simp(code):
    """The offsets of each `simp` or `rw` with a `rfl` after it: its line, not the `rfl`, tells one place from another."""
    found, lines, pos = [m.start() for m in SIMP_THEN.finditer(code)], code.split("\n"), 0
    for k, line in enumerate(lines):
        if m := SIMP_LINE.match(line):
            j = k + 1
            while j < len(lines) and (not lines[j].strip() or len(lines[j]) - len(lines[j].lstrip()) > m.end()):
                j += 1
            if j < len(lines) and len(lines[j]) - len(lines[j].lstrip()) == m.end() and RFL_LINE.match(lines[j], m.end()):
                found.append(pos + m.end())
        pos += len(line) + 1
    return found


def statements(code):
    """The statement of each declaration, as (offset, text)."""
    lines, offsets, pos = code.split("\n"), [], 0
    for line in lines:
        offsets.append(pos)
        pos += len(line) + 1
    starts = [k for k, x in enumerate(lines) if x[:1].strip() and not x.startswith((")", "]", "}", "|", ":"))]
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        if not DECLARATION.match("\n".join(lines[a:b])):
            continue
        k = body_line(lines[a:b])
        if k is None:
            yield offsets[a], "\n".join(lines[a:b])
            continue
        above, last = lines[a:a + k], lines[a + k]
        end = next((m.end() for m in re.finditer(":=|where", last) if body_line(above + [last[:m.end()]]) is not None), 0)
        yield offsets[a], "\n".join(above + [last[:end]])


def places(text):
    """The findings of a file: for each kind the offsets in the text."""
    code, found = mask(text), {}
    found["change"] = [m.start() for m in CHANGE.finditer(code)]
    found["show-from-rfl"] = [m.start() for m in SHOW.finditer(code)]
    found["local-instance"] = [m.start() for m in LOCAL.finditer(code) for name in (m[1] or "x").split() if name != "in"]
    found["instance-in-statement"] = [a + m.start() for a, s in statements(code) for m in IN_STATEMENT.finditer(s)]
    found["explicit-application"] = [m.start() for m in APPLIED.finditer(code) if takes_argument(code, m)]
    found["rfl-after-simp"] = sorted(rfl_after_simp(code))
    return found


def git(root, *args, data=None):
    """The output of a git command, as bytes."""
    return subprocess.run(["git", "-C", root, *args], input=data, capture_output=True, check=True).stdout


def changed(root, base):
    """The Lean files that differ from the commit `base`, as (path, or "" if it is gone; earlier path or `None`), with the untracked ones."""
    fields = git(root, "diff", "--name-status", "-z", "-M", base, "--", "*.lean").decode().split("\0")[:-1]
    out, k = [], 0
    while k < len(fields):
        if fields[k][0] in "RC":
            out.append((fields[k + 2], fields[k + 1]))
            k += 3
        else:
            out.append((fields[k + 1] if fields[k][0] != "D" else "", fields[k + 1] if fields[k][0] != "A" else None))
            k += 2
    new = git(root, "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean").decode().split("\0")[:-1]
    return sorted(out + [(f, None) for f in new])


def check(root, base, listed=False):
    """Print the findings against `base` and return the exit status."""
    try:
        start = git(root, "rev-parse", "--verify", f"{base}^{{commit}}").decode().strip()
    except subprocess.CalledProcessError:
        print(f"check_growth: git does not have the commit {base}; fetch it")
        return 2
    files, bad, read, counts, gone = changed(root, start), 0, 0, [], collections.Counter()
    for path, origin in files:
        text = ""
        if path:
            with open(os.path.join(root, path), encoding="utf8") as h:
                text = h.read()
        earlier = git(root, "show", f"{start}:{origin}").decode() if origin else ""
        old, new = ({kind: [line_at(t, p) for p in ps] for kind, ps in places(t).items()} for t in (earlier, text))
        counts.append((path, old, new))
        for kind in old:
            left = collections.Counter(x for _, x in old[kind]) - collections.Counter(x for _, x in new[kind])
            gone.update({(kind, x): n for x, n in left.items()})
    for path, old, new in counts:
        for kind in new:
            grown, known, fresh = len(new[kind]) - len(old[kind]), collections.Counter(x for _, x in old[kind]), []
            if grown <= 0:
                continue
            for number, line in new[kind]:
                known[line] -= 1
                if known[line] < 0 and gone[kind, line] > 0:
                    gone[kind, line] -= 1
                    grown -= 1
                elif known[line] < 0:
                    fresh.append(f"  {number}: {line}")
            if grown <= 0:
                continue
            to_read = kind in FOR_THE_READER
            bad, read = bad + (not to_read), read + to_read
            print(f"{path}: {kind}: {len(new[kind])}, before {len(old[kind])}{', to be read' if to_read else ''}")
            if listed:
                print("\n".join(dict.fromkeys(fresh)))
    print(f"check_growth: {bad} finding(s) and {read} to be read in {len(files)} changed file(s) against {start[:10]}")
    return int(bad > 0)


def line_at(text, pos):
    """The number and the text of the line at an offset."""
    start = text.rfind("\n", 0, pos) + 1
    return text.count("\n", 0, pos) + 1, text[start:(text + "\n").index("\n", pos)].strip()


def self_test():
    cases = [
        ("change", "  change a = b\n  · change x at h\n  simp; change c\n", 3),
        ("change", "-- change\n/- change -/\n  exact base.change \"change\" h.change change_of change'\n", 0),
        ("show-from-rfl", "  rw [show a = b from rfl, show a\n    = c by rfl]\n  simp [show p ↔ q from Iff.rfl]\n  rw [a, ← (rfl : a = b)]\n", 4),
        ("show-from-rfl", "  show a = b\n  rfl\n  rw [show a = b from h, show c by simp]\n  exact show a from rfl.symm\n  exact f (rfl : a = b)\n  exact ⟨a, (rfl : a = b)⟩\n", 0),
        ("local-instance", "local instance : A := x\nattribute [local instance 10] a b\n  c in\nattribute [-instance] d\n@[local instance] def e : A := x\n", 6),
        ("local-instance", "attribute [instance] a\nattribute [local simp] b\ninstance : A := x\n", 0),
        ("instance-in-statement", "theorem a :\n    letI := x; haveI : P := y\n    let _ : Q := y; have : R := y; let n : S := y\n    p := by\n  letI := z\n", 4),
        ("instance-in-statement", "theorem a (h : p) : q := by letI := z; exact h\ndef b : A where\n  x := letI := y; z\n", 0),
        ("explicit-application", "  exact @f.{u} _ _ x\n  have := (@g\n    y)\n  exact a <| @f ⊤\n  use @f <| x\n", 4),
        ("explicit-application", "@[simp]\n  exact (@Flat.{u} : P) (P := @Etale) (@IsFinite) @Surj ⊓ @Flat\n  exact x.cover @Flat (y z)\n  let P := @Etale\n  exact h\n  | @mk a b =>\n  exact fun @x y ↦ y\n", 0),
        ("rfl-after-simp", "  rw [a,\n    b]\n  rfl\n  · simp\n    rfl\n  simp <;> rfl\n  exact by rw [a]; rfl\n", 4),
        ("rfl-after-simp", "  rw [a]\n\n  exact Iff.rfl\n  x (by\n    simp\n    rfl)\n  rw [a [b],\n    c]; rfl\n  erw [a] <;> [rfl; b]\n", 4),
        ("rfl-after-simp", "  rw [a]\n  exact b\n  rfl\n  · simp\n  rfl\n  rw [a]; exact h rfl\n", 0),
    ]
    for kind, text, want in cases:
        assert len(places(text)[kind]) == want, (kind, text, places(text)[kind])
    text = "  simp [a]\n  rfl\n  rw [b,\n    c]; rfl\n"
    assert [line_at(text, p) for p in places(text)["rfl-after-simp"]] == [(1, "simp [a]"), (3, "rw [b,")]
    assert line_at("a\n  b c\n", 5) == (2, "b c")
    with tempfile.TemporaryDirectory() as root:
        def write(name, text):
            with open(os.path.join(root, name), "w", encoding="utf8") as h:
                h.write(text)

        def commit():
            git(root, "add", "-A")
            git(root, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "commit", "-qm", "t")

        def run(status, *lines):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                assert check(root, "base", True) == status, out.getvalue()
            assert all(x in out.getvalue() for x in lines), out.getvalue()
        git(root, "init", "-q")
        body = "".join(f"theorem a{k} : p{k} := h{k}\n" for k in range(20))
        write("A.lean", body + "  change a\n")
        write("B.lean", body.replace("a", "b") + "  change b\n")
        commit()
        run(2, "does not have the commit base")
        git(root, "branch", "base")
        run(0, "0 finding(s) and 0 to be read in 0 changed file(s)")
        os.rename(os.path.join(root, "A.lean"), os.path.join(root, "C.lean"))
        write("B.lean", body.replace("a", "b") + "  change c\n")
        commit()
        run(0, "0 finding(s) and 0 to be read in 2 changed file(s)")
        write("C.lean", body + "  change a\n  change d\n")
        run(1, "C.lean: change: 2, before 1\n  22: change d\n", "1 finding(s)")
        write("D.lean", "  change e\n")
        run(1, "D.lean: change: 1, before 0", "2 finding(s) and 0 to be read in 3 changed file(s)")
        os.remove(os.path.join(root, "B.lean"))
        write("D.lean", "  change b\n")
        run(1, "C.lean: change: 2, before 1", "1 finding(s) and 0 to be read in 3")
        write("D.lean", "  change b\n  change b\n")
        run(1, "D.lean: change: 2, before 0", "2 finding(s)")
        os.remove(os.path.join(root, "D.lean"))
        write("C.lean", body + "  change a\ntheorem c : letI := x; p := by\n  exact h\n")
        run(0, "C.lean: instance-in-statement: 1, before 0, to be read", "0 finding(s) and 1 to be read")
    print("check_growth self-test: ok")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    return self_test() if args.self_test else check(ROOT, args.base, args.list)


if __name__ == "__main__":
    sys.exit(main())
