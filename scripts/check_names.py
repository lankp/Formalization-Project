#!/usr/bin/env python3
"""Check, without a build, that the library's names written in full are declared.

    scripts/check_names.py [file ...]
    scripts/check_names.py --self-test

For every tracked `.lean` file outside `StacksProject/` and `coordination/` (or the files given),
each identifier of the code that starts with a namespace of the library (`ROOTS`) has to denote a
declaration of the file or of a module it imports, or a member of one (`S.mk`, `S.field`); after
`open` it has to be a namespace of these modules.  So a merge that brings together a renaming and
a use of the old name is found before the build.

The check reads the text.  It does not see names written without their full namespace, names in
comments and strings, or names under the namespaces of Mathlib and AxiomMath, and it takes any
name after that of a declaration for a member of it.

Exit status: 0 every name is declared; 1 some are not; 2 usage error.
"""
import re
import subprocess
import sys

ROOTS = ("FourierMukai", "RelativeFM", "RelativeWeakApprox")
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


SELF_TEST = {
    "FourierMukai/A.lean": """namespace FourierMukai.A
/-- `FourierMukai.A.gone` in a comment. -/
structure S where
  field : Nat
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


def main(argv):
    if argv[1:] == ["--self-test"]:
        result = undeclared(SELF_TEST)
        passed = result == SELF_TEST_RESULT
        print("check_names: self-test " + ("passed" if passed else f"failed: {result}"))
        return 0 if passed else 1
    if any(a.startswith("-") for a in argv[1:]):
        print(__doc__)
        return 2
    paths = subprocess.run(["git", "ls-files", "*.lean", ":!StacksProject", ":!coordination"],
                           check=True, capture_output=True, text=True).stdout.split()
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
    print(f"check_names: {len(result)} name(s) not declared, {len(argv[1:]) or len(paths)} files")
    return 1 if result else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
