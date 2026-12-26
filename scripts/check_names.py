#!/usr/bin/env python3
"""Check, without a build, that the library's names written in full are declared.

    scripts/check_names.py [file ...]
    scripts/check_names.py --self-test

For every tracked `.lean` file outside `StacksProject/` and `coordination/` (or the files given),
each identifier of the code that starts with a namespace of the library (`ROOTS`) has to denote a
declaration of the file or of a module it imports, or a member of one (`S.mk`, `S.field`); after
`open` it has to be a namespace of these modules.  So a merge that brings together a renaming and
a use of the old name is found before the build.

Without arguments it reads `results/COVERAGE.md` and `results/TAGS.md` too: a name of a declaration
there in backticks has to end the full name of a declaration of the library, or to be one of
`EXTERNAL`, the names of Mathlib and AxiomMath that these tables cite.  A name without a dot is
taken for one of a declaration if it has an underscore after its second character (`D_qc` is
mathematics).

The check reads the text.  It does not see names written without their full namespace, names in
comments and strings, or names under the namespaces of Mathlib and AxiomMath, and it takes any
name after that of a declaration for a member of it.

Exit status: 0 every name is declared; 1 some are not, or git lists no Lean file; 2 usage error.
"""
import re
import subprocess
import sys

ROOTS = ("FourierMukai", "RelativeFM", "RelativeWeakApprox")
TABLES = ("results/COVERAGE.md", "results/TAGS.md")
EXTERNAL = {
    "AlgebraicGeometry.Space.IsQuasiAffineHom.comp", "AlgebraicGeometry.Space.localRingDimension",
    "Adjunction.CommShift", "Bicategory.mateEquiv", "CategoryTheory.Bicategory.Adjunction",
    "CategoryTheory.Bicategory.conjugateEquiv", "CategoryTheory.Bicategory.conjugateEquiv_id",
    "CategoryTheory.Bicategory.mateEquiv", "CategoryTheory.Bicategory.mateEquiv_hcomp",
    "CategoryTheory.Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv",
    "CategoryTheory.Bicategory.mateEquiv_vcomp", "Functor.CommShift", "List.TFAE",
    "NatTrans.CommShift", "Space.HasFiniteTorDimension",
    "SheafOfModules.GradedModule.IsFiniteType",
    "smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp"}
NAME = r"[^\W\d][\w'!?]*"
TOKEN = re.compile(r"(?<![\w.'!?])(@?)(" + NAME + r"(?:\." + NAME + r")*)", re.UNICODE)
MODIFIERS = r"(?:(?:private|protected|noncomputable|nonrec|scoped|local|partial|public)\s+)*"
DECLARATION = re.compile(
    r"^((?:@\[[^\]]*\]\s*)?" + MODIFIERS + r")(theorem|lemma|def|abbrev|structure|class abbrev|"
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
    for number, line in enumerate(code.split("\n")):
        command = structure(line)
        if command:
            if command[0] == "end":
                close(stack, command[1])
            else:
                stack.append(command)
            continue
        m = DECLARATION.match(line)
        name = m.group(4).rstrip(".") if m else ""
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
    module = {path[:-5].replace("/", "."): path for path in texts}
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
                space = command == "open" and name in opened
                if not space and not any(h in known for h in heads):
                    result.append((path, number, name, any(h in everywhere for h in heads)))
    return result


FILE = re.compile(r"\.(?:lean|md|json|py|tsv|txt|toml|sh|tex)$")
FIELD = re.compile(r"^\s+((?:" + NAME + r"\s+)*" + NAME + r")\s*(?::(?!=)|[({\[⦃])", re.UNICODE)


def undeclared_in_tables(texts, tables):
    """`(path, line, name)` for the names of declarations in the tables that no file declares."""
    known = {path[:-5].replace("/", ".") for path in texts}
    for text in texts.values():
        code, fields = mask_comments(text), False
        for _, full, _, _ in declarations(code):
            known.update(prefixes(full))
        for line in code.split("\n"):
            if line[:1].strip():
                m = DECLARATION.match(line)
                fields = bool(m) and m.group(2) in ("structure", "class", "class inductive")
            elif fields and (m := FIELD.match(line)):
                known.update(m.group(1).split())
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
    "FourierMukai/A.lean": """namespace FourierMukai.A
/-- `FourierMukai.A.gone` in a comment. -/
structure S where
  field : Nat
  field_eq (n : Nat) : n = field
@[simp] theorem S.ext' : True := trivial
end FourierMukai.A
""",
    "FourierMukai/B.lean": """import FourierMukai.A
open FourierMukai.A FourierMukai.Gone
example := FourierMukai.A.S.field
example := @FourierMukai.A.S.ext'
example := FourierMukai.A.gone "FourierMukai.A.text"
example := _root_.FourierMukai.C.late
""",
    "FourierMukai/C.lean": """import FourierMukai.B
namespace FourierMukai
namespace C
instance (priority := low) late : True := trivial
end C
end FourierMukai
#check FourierMukai.C.late
""",
}
SELF_TEST_RESULT = [("FourierMukai/B.lean", 2, "FourierMukai.Gone", False),
                    ("FourierMukai/B.lean", 5, "FourierMukai.A.gone", False),
                    ("FourierMukai/B.lean", 6, "FourierMukai.C.late", True)]


SELF_TEST_TABLES = {"results/COVERAGE.md": """| `S.ext'`, `field_eq`, `C.late`, `FourierMukai.A.S`, `FourierMukai.A` |
| `D_qc`, `lem:a_b`, `FourierMukai/A.lean`, `A.lean`, `List.TFAE`, `_t` |
| `S.ext`, `FourierMukai.A.gone`, `isIso_gone`, `C.late.x` |
"""}
SELF_TEST_TABLES_RESULT = [("results/COVERAGE.md", 3, name) for name in
                           ("S.ext", "FourierMukai.A.gone", "isIso_gone", "C.late.x")]


def main(argv):
    if argv[1:] == ["--self-test"]:
        result = undeclared(SELF_TEST), undeclared_in_tables(SELF_TEST, SELF_TEST_TABLES)
        passed = result == (SELF_TEST_RESULT, SELF_TEST_TABLES_RESULT)
        print("check_names: self-test " + ("passed" if passed else f"failed: {result}"))
        return 0 if passed else 1
    if any(a.startswith("-") for a in argv[1:]):
        print(__doc__)
        return 2
    paths = subprocess.run(["git", "ls-files", "*.lean", ":!StacksProject", ":!coordination"],
                           check=True, capture_output=True, text=True).stdout.split()
    if not paths:
        print("check_names: git lists no Lean file")
        return 1
    unknown = sorted(set(argv[1:]) - set(paths))
    if unknown:
        print("check_names: not a tracked Lean file: " + " ".join(unknown))
        return 2
    texts = {}
    for path in paths:
        with open(path, encoding="utf-8") as f:
            texts[path] = f.read()
    result = undeclared(texts, argv[1:])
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
