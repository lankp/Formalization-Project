#!/usr/bin/env python3
"""Check, without a build, that the library's names written in full are declared.

    scripts/check_names.py [file ...]
    scripts/check_names.py --clashes
    scripts/check_names.py --self-test

For every tracked `.lean` file outside `coordination/` that is not taken from AxiomMath (or the files given),
each identifier of the code that starts with a namespace of the library (`ROOTS`) has to denote a
declaration of the file or of a module it imports, or a member of one (`S.mk`, `S.field`); after
`open` it has to be a namespace of these modules.  So a merge that brings together a renaming and
a use of the old name is found before the build.

Without arguments it reads `results/COVERAGE.md` too: a name of a declaration
there in backticks has to end the full name of a declaration or field of the library, or to be one of
`EXTERNAL`, the names of Mathlib and AxiomMath that these tables cite.  A name without a dot is
taken for one of a declaration if it has an underscore after its second character (`D_qc` is
mathematics).

The check reads the text.  It does not see names written without their full namespace, names in
comments and strings, or names under the namespaces of Mathlib, and it takes any
name after that of a declaration for a member of it.

`--clashes` looks for the declarations of the library, private ones included, whose full name is
that of a public declaration of Mathlib or AxiomMath, in every file of Mathlib and
every file taken from AxiomMath, and not only in those the library imports: the build shows such a clash only when one file comes to import
both declarations.  For the same reason it compares the files of `library/` that are not taken from
AxiomMath with each other: no name may be declared in two of them, unless it is private in each.
It does not see names that an attribute (`to_additive`, `reassoc`, `simps`, ...)
or a structure makes.

Exit status: 0 every name is declared, or no name clashes; 1 some are not, or some do, or there is
no Lean file to read; 2 usage error.
"""
import multiprocessing
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_gates import module as module_of, taken_files  # noqa: E402

ROOTS = ("DCAG", "RelativeFM", "RelativeWeakApprox")
TABLES = ("results/COVERAGE.md",)
MATHLIB = ".lake/packages/mathlib/Mathlib"
EXTERNAL = {
    "AlgebraicGeometry.Space.IsQuasiAffineHom.comp", "AlgebraicGeometry.Space.localRingDimension",
    "Adjunction.CommShift", "Bicategory.mateEquiv", "CategoryTheory.Bicategory.Adjunction",
    "CategoryTheory.Bicategory.conjugateEquiv", "CategoryTheory.Bicategory.conjugateEquiv_id",
    "CategoryTheory.Bicategory.mateEquiv", "CategoryTheory.Bicategory.mateEquiv_hcomp",
    "CategoryTheory.Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv",
    "CategoryTheory.Bicategory.mateEquiv_vcomp", "Functor.CommShift", "List.TFAE",
    "NatTrans.CommShift", "Space.HasFiniteTorDimension",
    "SheafOfModules.GradedModule.IsFiniteType",
    "exists_canonical_upperShriekCompIso", "exists_isInvertible_tensor_iso_of_isDualizingComplex",
    "isDualizingComplex_upperShriek_obj",
    "isIso_pushforwardRightAdjointToDerivedInternalHom_and_comp_evaluationOne",
    "smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp"}
MADE = "_assoc"  # the ending of the names that `reassoc` makes
NAME = r"[^\W\d][\w'!?]*"
TOKEN = re.compile(r"(?<![\w.'!?])(@?)(" + NAME + r"(?:\." + NAME + r")*)", re.UNICODE)
MODIFIERS = r"(?:(?:private|protected|noncomputable|nonrec|scoped|local|partial|public)\s+)*"
DECLARATION = re.compile(
    r"^[ \t]*((?:@\[[^\]]*\]\s*)?" + MODIFIERS + r")(theorem|lemma|def|abbrev|structure|class abbrev|"
    r"class inductive|class|inductive|irreducible_def|instance|alias)"
    r"((?:\s+\(priority[^)]*\))?\s+)([^\s:({\[⦃,]+)", re.UNICODE)
SCOPE = re.compile(r"^(?:@\[expose\]\s*)?(?:public\s+|noncomputable\s+)*(section|namespace|end|"
                   r"mutual)(?:\s+([^\s]+))?\s*$")
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", re.M)


def mask_comments(text):
    """`text` with the characters of comments and strings replaced by spaces, line by line."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text[i] == '"' and text[i - 1:i] != "'":
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append("".join("\n" if c == "\n" else " " for c in text[i:j + 1]))
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def structure(line):
    """`(kind, argument)` of a command that opens or closes a scope, or `None`."""
    m = SCOPE.match(line)
    return (("section" if m.group(1) == "mutual" else m.group(1)), m.group(2) or "") if m else None


def close(stack, name):
    """Remove from `stack`, a list of `(kind, name)`, what `end name` closes."""
    while stack:
        top = stack.pop()[1]
        if not name or not top or name == top or not name.endswith("." + top):
            break
        name = name[:-len(top) - 1]


def declarations(code):
    """`(line, full name, private, namespace)` for the declarations of a masked file."""
    result, stack = [], []
    lines = code.split("\n")
    for number, line in enumerate(lines):
        command = structure(line)
        if command:
            if command[0] == "end":
                close(stack, command[1])
            else:
                stack.append(command)
            continue
        m = DECLARATION.match("\n".join(lines[number:number + 2]))  # its name can be on the next
        name = m.group(4).rstrip(".") if m and m.start(2) < len(line) else ""
        if name:
            space = ".".join(s[1] for s in stack if s[0] == "namespace")
            full = name[7:] if name.startswith("_root_.") else (space + "." if space else "") + name
            result.append((number, full, "private" in m.group(1), space))
    return result


def prefixes(name):
    """`name` and its parents, longest first."""
    parts = name.split(".") if name else []
    return [".".join(parts[:k]) for k in range(len(parts), 0, -1)]


def undeclared(texts, paths=None):
    """`(path, line, name, declared in a module that is not imported)` for the names at fault."""
    code = {path: mask_comments(text) for path, text in texts.items()}
    names, spaces = {}, {}
    for path, masked in code.items():
        found, stack = declarations(masked), []
        names[path] = {full for _, full, _, _ in found}
        spaces[path] = {p for full in names[path] for p in prefixes(full)[1:]}
        for line in masked.split("\n"):  # a namespace without declarations exists too
            command = structure(line)
            if command and command[0] == "end":
                close(stack, command[1])
            elif command:
                stack.append(command)
                spaces[path].update(prefixes(".".join(s[1] for s in stack if s[0] == "namespace")))
    module = {module_of(path): path for path in texts}
    imports = {path: [module[m] for m in IMPORT.findall(text) if m in module]
               for path, text in texts.items()}
    everywhere = set().union(*names.values()) if names else set()
    result = []
    for path in paths or texts:
        seen, todo = set(), [path]
        while todo:
            p = todo.pop()
            if p not in seen:
                seen.add(p)
                todo.extend(imports[p])
        known = set().union(*(names[p] for p in seen))
        opened = set().union(*(spaces[p] for p in seen))
        command = ""
        for number, line in enumerate(code[path].split("\n"), 1):
            if line[:1].strip():
                command = line.split()[0]
            if command in ("import", "public", "namespace", "end"):
                continue
            for m in TOKEN.finditer(line):
                name = m.group(2)
                name = name[7:] if name.startswith("_root_.") else name
                if name.split(".")[0] not in ROOTS or "." not in name:
                    continue
                heads = prefixes(name)[:-1]
                space = name in opened and (command == "open" or " open " in line[:m.start()])
                if not space and not name.endswith(MADE) and not any(h in known for h in heads):
                    result.append((path, number, name, any(h in everywhere for h in heads)))
    return result


HEAD = re.compile(DECLARATION.pattern, re.M)


def declared_among(text, names):
    """`(line, full name)` for the public declarations of `text` with a full name in `names`, a
    dictionary from the last components to the full names.  The file is parsed only when it has a
    declaration with such a last component and contains the other components of the full name."""
    found = set()
    for m in HEAD.finditer(text):
        found.update(names.get(m.group(4).rstrip(".").rsplit(".", 1)[-1], ()))
    found = {full for full in found if all(part in text for part in full.split("."))}
    if not found:
        return []
    return [(number + 1, full) for number, full, private, _ in declarations(mask_comments(text))
            if full in found and not private]


def _clashes_in_file(path):
    with open(path, encoding="utf-8") as f:
        return [(full, path, number) for number, full in declared_among(f.read(), _names)]


def _set_names(names):
    global _names
    _names = names


def twice(texts):
    """`(path, line, name, other path, line)` for the names that two of the files declare, at least
    one of them publicly; the first place is the one named as declared again."""
    places = {}
    for path, text in texts.items():
        for number, full, private, _ in declarations(mask_comments(text)):
            places.setdefault(full, []).append((private, path, number + 1))
    result = []
    for full, found in places.items():
        (private, path, line), *others = sorted(found)
        if not private:
            result.extend((other, number, full, path, line) for _, other, number in others
                          if other != path)
    return sorted(result)


def clashes(texts, libraries):
    """`(path, line, name, path in a library, line)` for the names that a library declares too."""
    own, names = {}, {}
    for path, text in texts.items():
        for number, full, _, _ in declarations(mask_comments(text)):
            own.setdefault(full, []).append((path, number + 1))
            names.setdefault(full.rsplit(".", 1)[-1], set()).add(full)
    with multiprocessing.Pool(initializer=_set_names, initargs=(names,)) as pool:
        found = [c for part in pool.imap_unordered(_clashes_in_file, libraries, 200) for c in part]
    return sorted((path, number, full, other, line)
                  for full, other, line in found for path, number in own[full])


FILE = re.compile(r"\.(?:lean|md|json|py|tsv|txt|toml|sh|tex)$")
FIELD = re.compile(r"^\s+((?:" + NAME + r"\s+)*" + NAME + r")\s*(?::(?!=)|[({\[⦃])", re.UNICODE)


def undeclared_in_tables(texts, tables):
    """`(path, line, name)` for the names of declarations in the tables that no file declares."""
    known = {module_of(path) for path in texts}
    for text in texts.values():
        code, fields = mask_comments(text), None
        names = {number: full for number, full, _, _ in declarations(code)}
        for full in names.values():
            known.update(prefixes(full))
        for number, line in enumerate(code.split("\n")):
            if line[:1].strip():
                m = DECLARATION.match(line)
                fields = (names.get(number) if m and m.group(2) in
                          ("structure", "class", "class inductive") else None)
            elif fields and (m := FIELD.match(line)):
                known.update(f"{fields}.{field}" for field in m.group(1).split())
    ends = {name[k:] for name in known for k in [0, *(m.end() for m in re.finditer(r"\.", name))]}
    result = []
    for path, text in tables.items():
        for number, line in enumerate(text.split("\n"), 1):
            for name in re.findall(r"`([^`]+)`", line):
                if (re.fullmatch(NAME + r"(?:\." + NAME + r")*", name) and not FILE.search(name)
                        and ("." in name or "_" in name[2:]) and name[0] != "_"
                        and name not in ends and name not in EXTERNAL):
                    result.append((path, number, name))
    return result


SELF_TEST = {
    "library/A.lean": """namespace DCAG.A
/-- `DCAG.A.gone` in a comment. -/
structure S where
  field : Nat
  field_eq (n : Nat) : n = field
@[simp] theorem S.ext' : True := trivial
theorem
    _root_.DCAG.A.far : True := trivial
end DCAG.A
""",
    "library/B.lean": """import A
open DCAG.A DCAG.Gone
example := DCAG.A.S.field
example := @DCAG.A.S.ext'
example := DCAG.A.gone "DCAG.A.text"
example := _root_.DCAG.C.late
example := DCAG.A.far
""",
    "library/C.lean": """import B
namespace DCAG
namespace C
instance (priority := low) late : True := trivial
end C
end DCAG
#check DCAG.C.late
""",
}
SELF_TEST_RESULT = [("library/B.lean", 2, "DCAG.Gone", False),
                    ("library/B.lean", 5, "DCAG.A.gone", False),
                    ("library/B.lean", 6, "DCAG.C.late", True)]


SELF_TEST_TABLES = {"results/COVERAGE.md": """| `S.ext'`, `field_eq`, `DCAG.A.S.field_eq`, `C.late`, `DCAG.A.S`, `DCAG.A` |
| `D_qc`, `lem:a_b`, `library/A.lean`, `A.lean`, `List.TFAE`, `_t` |
| `S.ext`, `DCAG.A.gone`, `isIso_gone`, `C.late.x`, `S.gone_eq` |
"""}
SELF_TEST_TABLES_RESULT = [("results/COVERAGE.md", 3, name) for name in
                           ("S.ext", "DCAG.A.gone", "isIso_gone", "C.late.x", "S.gone_eq")]


SELF_TEST_LIBRARY = """/- theorem DCAG.C.late in a comment -/
namespace DCAG
namespace A
private theorem S.ext' : True := trivial
@[simp]
public theorem S.other : True := trivial
end A
theorem _root_.DCAG.C.late : True := trivial
theorem late : True := trivial
end DCAG
"""
SELF_TEST_LIBRARY_RESULT = [(8, "DCAG.C.late")]


SELF_TEST_TWICE = {
    "library/A.lean": """namespace A
theorem same : True := trivial
private theorem hidden : True := trivial
theorem seen : True := trivial
end A
""",
    "library/B.lean": """theorem A.same : True := trivial
private theorem A.hidden : True := trivial
private theorem A.seen : True := trivial
theorem same : True := trivial
""",
}
SELF_TEST_TWICE_RESULT = [("library/B.lean", 1, "A.same", "library/A.lean", 2),
                          ("library/B.lean", 3, "A.seen", "library/A.lean", 4)]


def main(argv):
    if argv[1:] == ["--self-test"]:
        names = {"late": {"DCAG.C.late"}, "ext'": {"DCAG.A.S.ext'"},
                 "other": {"DCAG.S.other"}}
        result = (undeclared(SELF_TEST), undeclared_in_tables(SELF_TEST, SELF_TEST_TABLES),
                  declared_among(SELF_TEST_LIBRARY, names), twice(SELF_TEST_TWICE))
        passed = result == (SELF_TEST_RESULT, SELF_TEST_TABLES_RESULT, SELF_TEST_LIBRARY_RESULT,
                            SELF_TEST_TWICE_RESULT)
        print("check_names: self-test " + ("passed" if passed else f"failed: {result}"))
        return 0 if passed else 1
    clash = argv[1:] == ["--clashes"]
    if any(a.startswith("-") for a in argv[1:]) and not clash:
        print(__doc__)
        return 2
    paths = subprocess.run(["git", "ls-files", "*.lean", ":!coordination"],
                           check=True, capture_output=True, text=True).stdout.split()
    if not paths:
        print("check_names: git lists no Lean file")
        return 1
    unknown = [] if clash else sorted(set(argv[1:]) - set(paths))
    if unknown:
        print("check_names: not a tracked Lean file: " + " ".join(unknown))
        return 2
    texts = {}
    for path in paths:
        with open(path, encoding="utf-8") as f:
            texts[path] = f.read()
    if clash:
        taken = set(taken_files())
        libraries = [os.path.join(folder, name) for folder, _, files in os.walk(MATHLIB)
                     for name in files if name.endswith(".lean")]
        if not libraries:
            print(f"check_names: no Lean file in {MATHLIB}")
            return 1
        libraries = sorted(libraries) + sorted(taken)
        own = {path: text for path, text in texts.items() if path not in taken}
        found = clashes(own, libraries)
        again = twice({path: text for path, text in own.items() if path.startswith("library/")})
        for path, number, name, other, line in found + again:
            print(f"{path}:{number}: {name} is declared in {other}:{line} too")
        print(f"check_names: {len(found)} name(s) of Mathlib or AxiomMath declared again, "
              f"{len(again)} of the library, {len(libraries)} files of the two read")
        return 1 if found or again else 0
    result = undeclared(texts, argv[1:] or sorted(set(paths) - set(taken_files())))
    for path, number, name, elsewhere in result:
        print(f"{path}:{number}: {name} is "
              + ("declared in a module that is not imported" if elsewhere else "not declared"))
    tables = {}
    for path in () if argv[1:] else TABLES:
        with open(path, encoding="utf-8") as f:
            tables[path] = f.read()
    missing = undeclared_in_tables(texts, tables)
    for path, number, name in missing:
        print(f"{path}:{number}: `{name}` is not declared")
    print(f"check_names: {len(result) + len(missing)} name(s) not declared, "
          f"{len(argv[1:]) or len(paths)} files, {len(tables)} tables")
    return 1 if result or missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
