#!/usr/bin/env python3
"""Move Lean files to the module system.

    python3 scripts/to_modules.py [FILE]...     the given files, or every file of `FourierMukai/`
    python3 scripts/to_modules.py --self-test

After the header of a file comes `module`, every `import` becomes a `public import`, and after the
module docstring a section begins that lasts to the end of the file:

* `@[expose] public section`, which shows the bodies of the definitions to the files that import it;
* `public section` if the file declares nothing but theorems, whose proofs are never shown;
* `public meta section`, with `public meta import`, if the file extends Lean itself (`initialize`).

A `noncomputable section` right after the module docstring becomes part of it, and the definitions
listed in `HIDDEN` get `@[no_expose]`.  A file whose form the script does not understand is an error.
A file that is a module already is left as it is, so the script can be run again after a merge.  A
module cannot import a file that is not one: a file importing a file of this repository that is
neither a module nor converted in the same run is an error.  After an error nothing is written.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_gates import after_imports, git_files, import_block, imports  # noqa: E402
from verify_sources import strip  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IMPORT = re.compile(r'^import(?=\s)', re.M)
# What may stand between the module docstring and a section that lasts to the end of the file.
BEFORE_SECTION = r'(?:\s*\n|(?:open|universe)\s[^\n]*\n(?:[ \t]+\S[^\n]*\n)*)*'
SECTION = re.compile(rf'({BEFORE_SECTION})(?:@\[expose\] )?public (noncomputable )?section\n\n?')
KEYWORD = (r'(?:def|abbrev|instance|structure|class|inductive|coinductive|irreducible_def|opaque|'
           r'notation\d*|infix[lr]?|prefix|postfix|syntax|declare_syntax_cat|macro|macro_rules|elab|'
           r'elab_rules|simproc|initialize|alias)')
MODIFIER = r'(?:noncomputable|protected|private|local|scoped|unsafe|partial|nonrec|public|meta)'
DEFINITION = re.compile(rf'^\s*(?:{MODIFIER}\s+)*{KEYWORD}\b', re.M)
# These words are no part of a term, so one that `DEFINITION` does not find is a command not understood.
UNKNOWN = re.compile(r'(?<![\w.])(?:def|abbrev|structure|inductive|irreducible_def|opaque|notation\d*)(?![\w.])')
SCOPE = re.compile(r'^(?:(?:@\[expose\]|public|meta|noncomputable)\s+)*(section|namespace|mutual|end)\b', re.M)
# The definitions whose body names private declarations outside a proof: it cannot be shown.
_TATE = 'FourierMukai/ForStacks/RingTheory/DividedPowers/TateResolution/'
HIDDEN = {
    'FourierMukai/ForMathlib/CategoryTheory/Shift/ExtendFamily.lean': ['ofShiftClosure'],
    _TATE + 'AcyclicClosureExistence.lean': ['TateDatum.minimalCycles'],
    _TATE + 'CycleTower.lean': ['cycleTowerDifferential'],
    _TATE + 'CycleTowerResolution.lean': ['cycleTowerAugmentation'],
}


def without_attributes(code):
    """The text without its attributes `@[…]`, `scoped[…]` and its prefixes `open … in`, so that a
    command begins its line."""
    out, i = [], 0
    while m := re.compile(r'(@|\bscoped)\[').search(code, i):
        depth, j = 1, m.end()
        while j < len(code) and depth:
            depth += {'[': 1, ']': -1}.get(code[j], 0)
            j += 1
        out.append(code[i:m.start()])
        i = j
    code = ''.join(out) + code[i:]
    return re.sub(r'^\s*(?:open|variable|omit|include|set_option|attribute|universe)\b[^\n]*?\sin\b', '', code,
                  flags=re.M)


def has_definition(code):
    """Whether the comment-free text `code` declares anything but theorems."""
    code = without_attributes(code)
    if DEFINITION.search(code):
        return True
    if m := UNKNOWN.search(code):
        raise ValueError(f'`{m[0]}` in a command that is not understood')
    return False


def hide(body, names):
    """`@[no_expose]` on the definitions `names`."""
    for name in names:
        pattern = rf"^(?:@\[([^\]]*)\]\s*)?((?:noncomputable\s+|protected\s+)*def\s+{re.escape(name)})(?![\w.'])"
        body, n = re.subn(pattern, lambda m: f'@[{", ".join(filter(None, ["no_expose", m[1]]))}] {m[2]}', body, flags=re.M)
        if n != 1:
            raise ValueError(f'{n} definitions `{name}` to hide')
    return body


def check_scopes(body):
    """An error if an `end` closes the section that is to last to the end of the file."""
    depth = 0
    for m in SCOPE.finditer(strip(body)):
        depth += -1 if m[1] == 'end' else 1
        if depth < 0:
            raise ValueError('an `end` closes the section after the module docstring')


def is_module(text):
    return re.match(r'(?:\s|/-(?!!).*?-/)*module\b', text, re.S) is not None


def convert(text, hidden=()):
    """The text of a file as a module, with `@[no_expose]` on the definitions `hidden`; a module is
    returned unchanged."""
    if is_module(text):
        return text
    if not after_imports(text).startswith('/-!'):
        raise ValueError('no module docstring after the imports')
    code, end = strip(text), import_block(text)[1]
    start = re.search(r'^(?:(?:public |meta )*import\s|/-!)', text, re.M).start()
    end = max(start, end)
    head, rest = text[start:end], text[end:]
    doc = rest.index('-/\n', rest.index('/-!')) + 3
    body, noncomputable = rest[doc:], False
    if m := SECTION.match(body):
        body, noncomputable = m[1] + body[m.end():], bool(m[2])
    elif m := re.match(r'\s*noncomputable section\n', body):
        body, noncomputable = body[m.end():], True
    if re.search(r'^(?:@\[expose\] )?public (?:noncomputable )?section\b', strip(body), re.M):
        raise ValueError('a `public section` that does not begin the file')
    check_scopes(body)
    body = hide(body, hidden)
    if re.search(r'^initialize\b', code, re.M):
        head, section = IMPORT.sub('public meta import', head), 'public meta section'
    else:
        head = IMPORT.sub('public import', head)
        section = 'public section'
        if has_definition(code):
            section = '@[expose] public section'
    if noncomputable:
        section = section.replace('section', 'noncomputable section')
    return text[:start] + 'module\n\n' + head + rest[:doc] + f'\n{section}\n' + body


def run(paths, read):
    """The converted texts by path, and the errors."""
    texts, errors = {}, []
    for path in paths:
        text = read(path)
        if text is None:
            errors.append(f'{path}: there is no such file')
            continue
        try:
            texts[path] = convert(text, HIDDEN.get(path, ()))
        except ValueError as error:
            errors.append(f'{path}: {error}')
    for path in texts:
        for mod in imports(texts[path]):
            other = mod.replace('.', '/') + '.lean'
            text = texts.get(other) or read(other)
            if text is not None and not is_module(text):
                errors.append(f'{path}: imports `{mod}`, which is not a module')
    return texts, errors


HEAD = '/-\nCopyright\n-/\n'
PRE = HEAD + 'import A\n\n/-! d -/\n\n'
POST = HEAD + 'module\n\npublic import A\n\n/-! d -/\n\n'
SELF_TEST = [
    ('definitions', HEAD + 'import A\nimport B\n\n/-! d -/\n\nnoncomputable section\n\ndef x := 0\n',
     HEAD + 'module\n\npublic import A\npublic import B\n\n/-! d -/\n\n'
     '@[expose] public noncomputable section\n\ndef x := 0\n'),
    ('theorems only', HEAD + 'import A\n\n/-! def x -/\n\ntheorem a : True := trivial\n',
     HEAD + 'module\n\npublic import A\n\n/-! def x -/\n\npublic section\n\ntheorem a : True := trivial\n'),
    ('section there already', HEAD + 'import A\n\n/-! d -/\n\n@[expose] public section\n\n@[simps] def x := 0\n',
     HEAD + 'module\n\npublic import A\n\n/-! d -/\n\n@[expose] public section\n\n@[simps] def x := 0\n'),
    ('extension of Lean', HEAD + 'import Lean\n\n/-! d -/\n\ninitialize x : Nat ← pure 0\n',
     HEAD + 'module\n\npublic meta import Lean\n\n/-! d -/\n\npublic meta section\n\n'
     'initialize x : Nat ← pure 0\n'),
    ('no import', HEAD + '\n/-! d -/\n\ndef x := 0\n',
     HEAD + '\nmodule\n\n/-! d -/\n\n@[expose] public section\n\ndef x := 0\n'),
    ('section after `open`', PRE + 'open Nat\n\n@[expose] public noncomputable section\n\ndef x := 0\n',
     POST + '@[expose] public noncomputable section\n\nopen Nat\n\ndef x := 0\n'),
    ('attribute with brackets', PRE + '@[simps (attr := foo [a])] def x := 0\n',
     POST + '@[expose] public section\n\n@[simps (attr := foo [a])] def x := 0\n'),
    ('`open … in`', PRE + 'open Nat in\ndef x := 0\n', POST + '@[expose] public section\n\nopen Nat in\ndef x := 0\n'),
    ('scoped notation', PRE + 'scoped[Foo] notation "a" => 1\n',
     POST + '@[expose] public section\n\nscoped[Foo] notation "a" => 1\n'),
    ('sections and namespaces that end', PRE + 'namespace A\n\nsection\n\ntheorem a : True := trivial\n\nend\n\nend A\n',
     POST + 'public section\n\nnamespace A\n\nsection\n\ntheorem a : True := trivial\n\nend\n\nend A\n'),
]
ERRORS = [
    ('noncomputable section that ends', PRE + 'noncomputable section\n\ndef x := 0\n\nend\n\ndef y := 0\n'),
    ('public section further down', PRE + 'def x := 0\n\npublic section\n\ndef y := 0\n\nend\n'),
    ('command not understood', PRE + '#eval 0 def x := 0\n'),
    ('no module docstring', HEAD + 'import A\n\ndef x := 0\n'),
]


def self_test():
    failures = 0
    for name, before, after in SELF_TEST:
        got = convert(before)
        if got != after or convert(got) != got:
            failures += 1
            print(f'FAIL {name}: got\n{got}')
    for name, text in ERRORS:
        try:
            got = convert(text)
            failures += 1
            print(f'FAIL {name}: no error, got\n{got}')
        except ValueError:
            pass
    if hide('@[simp] def x := 0\n\ndef y := 0\n', ['x', 'y']) != \
            '@[no_expose, simp] def x := 0\n\n@[no_expose] def y := 0\n':
        failures += 1
        print('FAIL definitions to hide')
    files = {'A.lean': HEAD + '\n/-! d -/\n', 'B.lean': HEAD + 'import A\n\n/-! d -/\n'}
    for paths, want in ((['A.lean', 'B.lean'], 0), (['B.lean'], 1), (['C.lean'], 1)):
        if len(run(paths, files.get)[1]) != want:
            failures += 1
            print(f'FAIL order: {paths}')
    print('to_modules self-test: ' + ('ok' if not failures else f'{failures} failure(s)'))
    return failures == 0


def read(path):
    path = os.path.join(ROOT, path)
    if not os.path.exists(path):
        return None
    with open(path, encoding='utf8') as handle:
        return handle.read()


def main(argv):
    if argv[1:] == ['--self-test']:
        return 0 if self_test() else 1
    if any(a.startswith('-') for a in argv[1:]):
        print(__doc__)
        return 0 if argv[1] in ('-h', '--help') else 2
    paths = argv[1:] or [f for f in git_files() if f.startswith('FourierMukai/') and f.endswith('.lean')]
    if not paths:
        print('to_modules: git lists no file of `FourierMukai/`')
        return 1
    texts, errors = run(paths, read)
    for error in errors:
        print(error)
    if errors:
        print(f'to_modules: {len(errors)} error(s), nothing written')
        return 1
    changed = [p for p in paths if texts[p] != read(p)]
    for path in changed:
        with open(os.path.join(ROOT, path), 'w', encoding='utf8') as handle:
            handle.write(texts[path])
    print(f'to_modules: {len(changed)} of {len(paths)} files converted')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
