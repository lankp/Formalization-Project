#!/usr/bin/env python3
"""Source checks of `scripts/verify_all.sh` (steps 5 and 6).

    python3 scripts/verify_sources.py scan      forbidden constructs in the Lean sources
    python3 scripts/verify_sources.py inputs    the `…Input`/`…Statement : Prop` of the three tiers
    python3 scripts/verify_sources.py --self-test

`scan` reports, outside comments and strings, every `sorry` (also `sorryAx`), `admit`, `axiom`,
`native_decide`, `unsafe`, and `set_option` of `autoImplicit`, `relaxedAutoImplicit` or
`maxSynthPendingDepth`, in `library/`, `test/`, `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/` and the
root files.  A folder without a Lean file, or a root file that is not there, is reported too.

`inputs` lists every definition `…Input : Prop` and `…Statement : Prop` of the modules of the three
tiers (the modules their roots import; a root that imports none is an error), with the
declaration of those modules that proves it (a `theorem`, `lemma`, `def` or
`instance` whose conclusion is that proposition), or, failing one, the place `results/COVERAGE.md`
or `results/TODO.md` lists it as open.  A proposition that is neither is reported.

Both exit 1 when something is reported (for `inputs`: an unaccounted proposition).  The self-test
plants a defect of each kind in a small tree and expects it to be reported.
"""
import contextlib, io, os, re, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_gates import imports, source  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ('library', 'test')
TIERS = ('DerivedCategoriesAndAlgebraicGeometry', 'DerivedCategoriesAndAlgebraicGeometrySpaces', 'DerivedCategoriesAndAlgebraicGeometryFull')
EXTRA = tuple(f'library/lean/{t}.lean' for t in TIERS)
FORBIDDEN = re.compile(
    r"\bsorry(?:Ax)?\b|\badmit\b|(?<![\w.«])axiom(?![\w.'»])|\bnative_decide\b|\bunsafe\b"
    r'|set_option\s+(?:autoImplicit|relaxedAutoImplicit|maxSynthPendingDepth)\b', re.M)
DEF = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:protected\s+)?(?:def|abbrev)\s+"
                 r"([\w.']*(?:Input|Statement))\b", re.M)
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+|protected\s+)?"
                  r"(theorem|lemma|def|abbrev|instance)\s+([\w.'«»]*)", re.M)


def tier_files(root):
    """The files of the modules a root file imports: the root files list every module of their tier."""
    text = open(os.path.join(ROOT, f'library/lean/{root}.lean'), encoding='utf8').read()
    names = [m for m in imports(text) if m not in TIERS]
    for m in [m for m in names if m.startswith(root + '.')]:      # a root divided into several files
        names.remove(m)
        names += imports(open(os.path.join(ROOT, source(m, ROOT)), encoding='utf8').read())
    return [f for f in (source(m, ROOT) for m in names) if f.startswith('library/')]


def lean_files(dirs):
    for d in dirs:
        for base, _, names in os.walk(os.path.join(ROOT, d)):
            for n in sorted(names):
                if n.endswith('.lean'):
                    yield os.path.relpath(os.path.join(base, n), ROOT)


RAW = re.compile(r'(?<![\w.])r(#*)"')


def strip(text):
    """The text with comments, docstrings and string literals blanked (newlines kept).  The
    character `'"'` opens no string, and in a raw string `r"…"`, `r#"…"#` a backslash is a character."""
    out, i, n = [], 0, len(text)
    blank = lambda s: re.sub(r'[^\n]', ' ', s)
    while i < n:
        if text.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('-/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append(blank(text[i:j])); i = j
        elif text.startswith('--', i):
            j = text.find('\n', i); j = n if j < 0 else j
            out.append(blank(text[i:j])); i = j
        elif text.startswith(("'\"'", "'\\\"'"), i):
            j = text.index("'", i + 1) + 1
            out.append(blank(text[i:j])); i = j
        elif raw := RAW.match(text, i):
            j = text.find('"' + raw[1], raw.end()); j = n if j < 0 else j + 1 + len(raw[1])
            out.append(blank(text[i:j])); i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(blank(text[i:j + 1])); i = j + 1
        else:
            out.append(text[i]); i += 1
    return ''.join(out)


def scan():
    hits, files = [], list(lean_files(LIBS))
    for d in LIBS:
        if not any(f.startswith(d + os.sep) for f in files):
            hits.append(f'{d}/: no Lean file was found')
    for e in EXTRA:
        if e not in files:
            hits.append(f'{e}: there is no such file')
    for f in files:
        code = strip(open(os.path.join(ROOT, f), encoding='utf8').read())
        for m in FORBIDDEN.finditer(code):
            line = code.count('\n', 0, m.start()) + 1
            hits.append(f'{f}:{line}: {m.group().strip()}')
    for h in hits:
        print(h)
    print(f'scan: {len(hits)} finding(s) in {len(files)} Lean files')
    return 1 if hits else 0


def assign(code, start):
    """The position of the `:=` that ends the signature beginning at `start` (outside brackets),
    or -1."""
    depth = 0
    for i in range(start, len(code) - 1):
        c = code[i]
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == ':' and code[i + 1] == '=' and depth == 0:
            return i
    return -1


def conclusion(sig):
    """The part of a declaration signature after its last top-level `:`."""
    depth, last = 0, -1
    for i, c in enumerate(sig):
        if c in '([{⦃':
            depth += 1
        elif c in ')]}⦄':
            depth -= 1
        elif c == ':' and depth == 0 and sig[i + 1:i + 2] != '=':
            last = i
    return sig[last + 1:] if last >= 0 else ''


def inputs():
    props = []
    tiers = [tier_files(t) for t in TIERS]
    for t, found in zip(TIERS, tiers):
        if not found:
            print(f'inputs: {t}.lean imports no module')
            return 1
    files, full = sum(tiers, []), tiers[2]
    for f in files:
        code = strip(open(os.path.join(ROOT, f), encoding='utf8').read())
        for m in DEF.finditer(code):
            sig = code[m.end():assign(code, m.end())]
            if conclusion(sig).strip() == 'Prop':
                props.append((m.group(1).split('.')[-1], f, code.count('\n', 0, m.start()) + 1))
    proofs = {}
    for f in files:
        code = strip(open(os.path.join(ROOT, f), encoding='utf8').read())
        for m in DECL.finditer(code):
            stop = assign(code, m.end())
            nxt = DECL.search(code, m.end())
            if stop < 0 or (nxt and nxt.start() < stop):
                continue
            sig = code[m.end():stop]
            for name in set(re.findall(r"[\w']+(?:Input|Statement)\b", conclusion(sig))):
                # A proof is conditional when its hypotheses name another input or statement.
                others = set(re.findall(r"[\w']+(?:Input|Statement)\b", sig)) - {name}
                proofs.setdefault(name, []).append((
                    not others, f in full,
                    f'{m.group(2)} ({f}:{code.count(chr(10), 0, m.start()) + 1})'))
    listed = {}
    for doc in ('results/COVERAGE.md', 'results/TODO.md'):
        for n, line in enumerate(open(os.path.join(ROOT, doc), encoding='utf8'), 1):
            for name in re.findall(r"[\w']+(?:Input|Statement)\b", line):
                listed.setdefault(name, f'{doc}:{n}')
    proved, open_, missing = [], [], []
    for name, f, line in props:
        best = max(proofs.get(name, []), default=None)
        if best and best[0]:
            proved.append(f'{name} ({f}:{line}) — proved by {best[2]}')
        elif name in listed:
            via = f'; conditional proof {best[2]}' if best else ''
            open_.append(f'{name} ({f}:{line}) — open, listed at {listed[name]}{via}')
        else:
            via = f' (only conditional proofs, e.g. {best[2]})' if best else ''
            missing.append(f'{name} ({f}:{line}) — neither proved nor listed as open{via}')
    for title, rows in (('proved', proved), ('open', open_), ('unaccounted', missing)):
        print(f'## {title}: {len(rows)}')
        for r in rows:
            print('  ' + r)
    print(f'inputs: {len(props)} propositions in {len(files)} modules, {len(proved)} proved, '
          f'{len(open_)} open, {len(missing)} unaccounted')
    return 1 if missing else 0


SELF_FILES = {
    'library/A.lean': '/-- `sorry`, axiom -/\ntheorem a : "sorry" = "sorry" := rfl  -- sorry\n'
                           'def axioms_of := Foo.axiom\n',
    'library/B.lean': 'def b := 0\n', 'library/C.lean': 'def c := 0\n',
    'test/T.lean': '#print axioms a\n', 'library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/X.lean': 'def x := 0\n',
    'library/lean/DerivedCategoriesAndAlgebraicGeometry.lean': 'import A\n', 'library/lean/DerivedCategoriesAndAlgebraicGeometrySpaces.lean': 'import B\n',
    'library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean': 'import C\n',
    'library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples.lean': 'import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.X\n',
    'results/COVERAGE.md': 'openInput is open\n', 'results/TODO.md': '\n'}
# (check, defect, file, its new text or what is added to it, or `None` to remove it)
SELF_TEST = [
    *((scan, f'{word!r}', 'library/A.lean', word + '\n') for word in (
        'example : 1 = 2 := by sorry', 'example : 1 = 2 := sorryAx _', 'example : 1 = 2 := by admit',
        'axiom z : 1 = 2', '@[simp] axiom z : 1 = 2', 'noncomputable axiom z : Nat',
        'public axiom z : Nat', 'example : 1 = 1 := by native_decide', 'unsafe def z := 0',
        'set_option autoImplicit true', 'set_option relaxedAutoImplicit true',
        'set_option maxSynthPendingDepth 9 in', "def q := '\"'\nexample : 1 = 2 := by sorry",
        "def q := '\\\"'\nexample : 1 = 2 := by sorry",
        'def q := r"\\"\nexample : 1 = 2 := by sorry',
        'def q := r#"""#\nexample : 1 = 2 := by sorry')),
    *((scan, f'sorry in {f}', f, 'example : 1 = 2 := by sorry\n') for f in (
        'test/T.lean', 'library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/X.lean', 'library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples.lean')),
    (scan, 'no file in a folder', 'test/T.lean', None),
    (scan, 'no root file', 'library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean', None),
    *((inputs, f'{word!r} in {f}', f, word + '\n') for f in ('library/A.lean', 'library/C.lean')
      for word in ('def zInput : Prop := 1 = 2', 'abbrev zStatement : Prop := 1 = 2')),
    (inputs, 'a root that imports nothing', 'library/lean/DerivedCategoriesAndAlgebraicGeometrySpaces.lean', ''),
]


def self_test():
    global ROOT
    root, failures = ROOT, 0
    clean = [(scan, 'clean tree', None, None), (inputs, 'clean tree', None, None),
             (inputs, 'a proposition that is proved', 'library/B.lean',
              'def zInput : Prop := 1 = 1\ntheorem z : zInput := rfl\n'),
             (inputs, 'a proposition listed as open', 'library/B.lean', 'def openInput : Prop := 1 = 2\n')]
    for want, cases in ((0, clean), (1, SELF_TEST)):
        for check, name, path, text in cases:
            files = dict(SELF_FILES)
            if text is None:
                files.pop(path, None)
            else:
                files[path] = files[path] + text if text else ''
            with tempfile.TemporaryDirectory() as ROOT, contextlib.redirect_stdout(io.StringIO()) as out:
                for f, content in files.items():
                    os.makedirs(os.path.dirname(os.path.join(ROOT, f)), exist_ok=True)
                    with open(os.path.join(ROOT, f), 'w', encoding='utf8') as handle:
                        handle.write(content)
                got = check()
            if got != want:
                failures += 1
                print(f'FAIL {check.__name__}, {name}: exit {got}, expected {want}\n{out.getvalue()}')
    ROOT = root
    print('verify_sources self-test: ' + ('ok' if not failures else f'{failures} failure(s)'))
    return 1 if failures else 0


if __name__ == '__main__':
    commands = {'scan': scan, 'inputs': inputs, '--self-test': self_test}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        print(__doc__)
        sys.exit(2)
    sys.exit(commands[sys.argv[1]]())
