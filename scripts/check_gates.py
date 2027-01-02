#!/usr/bin/env python3
"""The gates whose findings in older code are baselines that only shrink (AGENTS.md, "Checks").

    python3 scripts/check_gates.py [--log BUILD_LOG]... [--update]
    python3 scripts/check_gates.py --self-test

Counts findings per file and kind, compares them with `scripts/gates-baseline.txt` and fails on
any count above its baseline (a new finding); a count below its baseline is reported, and the
orchestrator then shrinks the baseline with `--update` (AGENTS.md, hard rule 4).  The kinds:

* `header`: the file does not begin with the header of AGENTS.md, "Files and Documentation";
* `module-docstring`: no module docstring (`/-! … -/`) right after the imports;
* `file-length`: more than 1 500 lines (not for `preprints/`: the comparator takes one
  challenge module for a source and a tier);
* `backward-option`, `allowUnsafeReducibility`, `maxHeartbeats`, `maxRecDepth`: occurrences of
  `set_option backward.…`, of `allowUnsafeReducibility`, of `set_option maxHeartbeats` or
  `synthInstance.maxHeartbeats`, and of `set_option maxRecDepth`;
* `command`: a line of `library/` that begins with a command such as `#print` or `#eval`, alone or
  after `open … in` or `set_option … in`; the axiom audits stand in `test/`;
* `warning:<kind>`: build warnings, read from the Lake logs given with `--log` (Lake replays the
  warnings of modules already built; a warning in several logs counts once); `<kind>` is the
  linter's name, or a short name of the message.  Without `--log` these are not compared.  A file that no log mentions keeps its
  baseline, since its library was not built, unless the file is gone.  In a file taken from
  AxiomMath the kinds `LEFT_OUT` below are no findings: a line over 100 characters
  (`scripts/check_taken.py` counts these) and a module with private declarations only.  By design
  (`BY_DESIGN` below) the comparator's statements in `preprints/` have `sorry`, and neither they
  nor the solutions in `test/Comparator/` begin with `module`;
* `root-import`: a module of `library/` that no root file imports, or that several do;
* `layer`: an import against "Architecture" in AGENTS.md (a library module importing a root file or
  a test module; a module importing one of a higher tier; a module of the first tier importing
  a file taken from AxiomMath; a module of the second tier importing one that
  `scripts/axiommath/spaces-imports.txt` does not list; a file taken from AxiomMath importing a
  root file or a test module, while it may import a library module of ours), or a top-level
  entry of the repository that the table `TOP` below does not know;
* `taken`: a file with AxiomMath's notice that does not name its origin and its change, or a file
  listed there that has no notice, does not exist, or that no root file, test, statement or example needs;
* `test-not-run`: a file of `test/` that nothing compiles: no library of `lakefile.toml`
  has it in its `globs`, `scripts/verify_all.sh` and `scripts/check_statements.sh` do not name it,
  and it is not one of the files `Tags<tier>.lean` that `scripts/tags.py` runs.

The files taken from AxiomMath (known by the notice at their head) are in no root file, and their other
findings are those of `scripts/check_taken.py` (AGENTS.md, hard rule 8).
Exit 1 if there is a new finding, if git lists no Lean file, or if a log is not that of a build.
"""
import argparse, collections, os, re, subprocess, sys, tempfile, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASELINE = os.path.join(ROOT, 'scripts', 'gates-baseline.txt')
HEADER = re.compile(r'/-\nCopyright \(c\) \d{4} Pat Lank\. All rights reserved\.\n'
                    r'Released under Apache 2\.0 license as described in the file LICENSE\.\n'
                    r'Authors: Pat Lank\n-/\n')
# The top-level entries of the repository ("Architecture" in AGENTS.md); anything else is a finding.
TOP = {'.claude', '.github', '.gitignore', 'AGENTS.md', 'CLAUDE.md', 'FORMALIZATION.md', 'LICENSE',
       'README.md', 'library', 'test', 'preprints',
       'artifacts', 'ci', 'comparator', 'coordination', 'formalization.yaml',
       'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'manuscripts', 'results', 'scripts',
       'sources.toml'}
# The root files, by tier: Mathlib alone, AxiomMath's algebraic spaces, the whole library.  A root may
# be divided into the files of the folder with its name, which it imports.
EXAMPLES = 'library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples'
ROOTS = ['DerivedCategoriesAndAlgebraicGeometry', 'DerivedCategoriesAndAlgebraicGeometrySpaces', 'DerivedCategoriesAndAlgebraicGeometryFull']
MATHLIB = {'Mathlib', 'Batteries', 'Lean', 'Std', 'Init', 'Qq', 'Aesop', 'Plausible',
           'ProofWidgets', 'ImportGraph', 'LeanSearchClient'}
NOTICES = tuple(f'/-\n{x} AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit '
                for x in ('From', 'Added to'))
# The whole notice: the origin and the licence.  A file `From` AxiomMath also says who changed it.
# A long path is broken after a `/`.
NOTICE = re.compile(r'/-\n(?:From|Added to) AxiomMath/Stacks \(\S+\), commit \w+[^\n]*:\n(?:\S+/\n)*\S+\.lean\b'
                    r'(?:(?!-/).)*Released under Apache 2\.0 license', re.S)
# Build warnings without a linter name, by the words of their message.
MESSAGES = [('designed for use with the module system', 'module-system-import'),
            ('has been deprecated', 'deprecated'), ('declaration uses', 'sorry')]
# The build warnings that are no findings in a file taken from AxiomMath.
LEFT_OUT = ('linter.style.longLine', 'linter.privateModule')
# The build warnings that are no findings in the comparator's statements and solutions, with their folders.
BY_DESIGN = {'sorry': ('preprints/',), 'module-system-import': ('preprints/', 'test/Comparator/')}


# The source folders of the libraries of `lakefile.toml`: they are no part of a module's name.
SOURCES = ('library/lean/', 'library/', 'test/')


def module(path):
    """The module of a Lean file."""
    return re.sub('^(?:' + '|'.join(SOURCES) + ')', '', path)[:-len('.lean')].replace('/', '.')


def source(name, root=ROOT):
    """The file of the module `name`."""
    path = name.replace('.', '/') + '.lean'
    return next((d + path for d in SOURCES if os.path.exists(os.path.join(root, d + path))), path)


def is_root(name):
    """Whether the module is a root file or a file of a divided one."""
    return name.split('.')[0] in ROOTS


def git_files():
    out = subprocess.run(['git', '-C', ROOT, 'ls-files'], capture_output=True, text=True,
                         check=True).stdout.split('\n')
    return [f for f in out if f]


COMMAND = re.compile(r'^(?:(?:open|set_option) [^\n]* in\s+)*#[a-z]\w*', re.M)
IMPORT_BLOCK = re.compile(r'\s*(?:--[^\n]*|/-(?!!).*?-/|module\b|'
                          r'(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s/-]\S*))', re.S)


def import_block(text):
    """The modules a Lean file imports, and the offset where its import block ends: the header,
    comments, `module` and the `import`s, with or without `public`, `meta` and `all` (an
    `import`'s module may be on the next line)."""
    pos, mods = 0, []
    while (m := IMPORT_BLOCK.match(text, pos)) and m.end() > pos:
        if m[1]:
            mods.append(m[1])
        pos = m.end()
    return mods, pos


def imports(text):
    """The modules imported by a Lean file."""
    return import_block(text)[0]


def after_imports(text):
    """The text after the header and the import block."""
    return text[import_block(text)[1]:].lstrip()


def compiled_tests(tests, root):
    """Those of the files `tests` of `test/` that a library or a script compiles."""
    read = lambda f: open(os.path.join(root, f), encoding='utf8').read()
    globs = [g for lib in tomllib.loads(read('lakefile.toml')).get('lean_lib', []) for g in lib.get('globs', [])]
    code = '\n'.join(l for s in ('verify_all.sh', 'check_statements.sh') for l in read('scripts/' + s).split('\n')
                     if not l.lstrip().startswith('#'))
    named = set(re.findall(r'test/\w+\.lean', code))
    named |= {f"test/Tags{r[len('DerivedCategoriesAndAlgebraicGeometry'):]}.lean" for r in ROOTS}

    def in_library(name):
        return any(name == g or g.endswith(('.+', '.*')) and name.startswith(g[:-1]) for g in globs)
    return {f for f in tests if f in named or in_library(module(f))}


def taken_files(root=ROOT):
    """The files of `library/` that were taken from AxiomMath: those with its notice."""
    out = set()
    for folder, _, names in os.walk(os.path.join(root, 'library')):
        for path in (os.path.join(folder, n) for n in names if n.endswith('.lean')):
            with open(path, encoding='utf8') as f:
                if f.read(200).startswith(NOTICES):
                    out.add(os.path.relpath(path, root))
    return out


def source_findings(files, root=ROOT):
    found = collections.Counter()
    lean = [f for f in files if f.endswith('.lean')]
    text = {f: open(os.path.join(root, f), encoding='utf8').read() for f in lean}
    names = collections.Counter(map(module, lean))
    taken = {module(f): f for f in taken_files(root)}
    for f in lean:
        if n := f.startswith('library/') and len(COMMAND.findall(text[f])):
            found['command', f] += n
    for f in {f for f in taken.values() if not NOTICE.match(text[f])
              or text[f].startswith(NOTICES[0]) and 'hanged by Pat Lank' not in text[f].split('-/')[0]}:
        found['taken', f] += 1
    need, todo = set(), [f for f in lean if f not in taken.values()]
    while todo:
        for f in {taken[i] for i in imports(text[todo.pop()]) if i in taken} & text.keys() - need:
            need.add(f)
            todo.append(f)
    ours = {module(f) for f in lean if f.startswith('library/') and not is_root(module(f))}
    for f in taken.values():
        if f in text and f not in need:
            found['taken', f] += 1
        for i in imports(text.pop(f, '')):
            if i.split('.')[0] not in MATHLIB and i not in taken and i not in ours:
                found['layer', f] += 1
    lean = list(text)
    for f, t in text.items():
        if not HEADER.match(t):
            found['header', f] += 1
        if not after_imports(t).startswith('/-!'):
            found['module-docstring', f] += 1
        if t.count('\n') > 1500 and not f.startswith('preprints/'):
            found['file-length', f] += 1
        for kind, pat in [('backward-option', r'set_option\s+backward\.'),
                          ('allowUnsafeReducibility', r'allowUnsafeReducibility'),
                          ('maxHeartbeats', r'set_option\s+(?:synthInstance\.)?maxHeartbeats'),
                          ('maxRecDepth', r'set_option\s+maxRecDepth')]:
            n = len(re.findall(pat, t))
            if n:
                found[kind, f] += n
    # roots and tiers
    for name, n in names.items():
        if n > 1:
            found['module-name', source(name, root)] += 1
    examples = {EXAMPLES + '.lean'} | {source(i, root) for i in imports(text.get(EXAMPLES + '.lean', ''))}
    library = {module(f): f for f in lean if f.startswith('library/') and not is_root(module(f)) and f not in examples}
    roots_of = collections.defaultdict(list)
    for t, r in enumerate(ROOTS):
        files_of = {module(f): f for f in lean if f.startswith('library/') and module(f).split('.')[0] == r}
        for f in files_of.values():
            for i in imports(text[f]):
                if not is_root(i):
                    roots_of[i].append(t)
        for m in files_of.keys() - {r} - set(imports(text.get(f'library/lean/{r}.lean', ''))):
            found['root-import', files_of[m]] += 1
    for m, f in library.items():
        if len(roots_of.get(m, [])) != 1:
            found['root-import', f] += 1
    tier = {m: min(roots_of.get(m, [2])) for m in library}
    listed = {l.strip() for l in open(os.path.join(root, 'scripts/axiommath/spaces-imports.txt'),
                                      encoding='utf8') if l.strip() and not l.startswith('#')}
    for m, f in library.items():
        for i in imports(text[f]):
            head = i.split('.')[0]
            if head in MATHLIB:
                continue
            if i in library:
                ok = tier[i] <= tier[m]
            elif i in taken:
                ok = tier[m] == 2 or (tier[m] == 1 and i in listed)
            else:  # a root file (each module names the modules it uses, so that a new module
                # rebuilds only what depends on it), a test module, the comparator's statements,
                # examples, or unknown
                ok = False
            if not ok:
                found['layer', f] += 1
    # A test module imports library modules and root files only; a solution of the comparator, a file
    # of `test/Comparator/`, may also import the modules of its own folder.
    for f in lean:
        if f.startswith('test/') or is_root(module(f)):
            for i in imports(text[f]):
                if f.startswith('test/Comparator/') and i.startswith(module(f) + '.'):
                    continue
                # the audit of the examples imports their root
                if f.startswith('test/') and i == module(EXAMPLES + '.lean'):
                    continue
                if i.split('.')[0] not in MATHLIB and i not in taken and i not in library and not is_root(i):
                    found['layer', f] += 1
    tests = {f for f in lean if f.startswith('test/')}
    for f in tests - compiled_tests(tests, root):
        found['test-not-run', f] += 1
    for top in sorted({f.split('/')[0] for f in files} - TOP):
        found['layer', top] += 1
    return found


def warning_findings(logs, taken=()):
    """Build warnings per file and kind, without those of the kinds `LEFT_OUT` in the files `taken`
    and those of `BY_DESIGN`, and the files the logs mention."""
    found, seen, counted = collections.Counter(), set(), set()
    for log in logs:
        lines = open(log, encoding='utf8', errors='replace').read().split('\n')
        for n, line in enumerate(lines):
            m = re.match(r'[⚠✔] \[\d+/\d+\] (?:Replayed|Built) (\S+)', line)
            if m:
                seen.add(source(m[1]))
            m = re.match(r'warning: (\S+?\.lean)(?::\d+:\d+)?: (.*)', line)
            if not m or line in counted:  # a module built for several targets is in several logs
                continue
            counted.add(line)
            path, msg = m[1], m[2]
            rest = []
            for nxt in lines[n + 1:n + 40]:
                if re.match(r'(warning|error|info): |[⚠✔✖] \[|Build completed', nxt):
                    break
                rest.append(nxt)
            linter = re.search(r'set_option linter\.([A-Za-z.]+) false', '\n'.join(rest))
            if linter:
                kind = 'linter.' + linter[1]
            else:
                kind = next((k for words, k in MESSAGES if words in msg), None)
                kind = kind or re.sub(r'[^a-z0-9]+', '-', re.sub(r'`[^`]*`', '', msg).lower())[:40].strip('-')
            path = os.path.relpath(os.path.join(ROOT, path), ROOT) if not os.path.isabs(path) \
                else os.path.relpath(path, ROOT)
            seen.add(path)
            if not (kind in LEFT_OUT and path in taken or path.startswith(BY_DESIGN.get(kind, ()))):
                found['warning:' + kind, path] += 1
    return found, seen


def is_build_log(log):
    """Whether a log shows a module built or replayed, or a build that ended well."""
    text = open(log, encoding='utf8', errors='replace').read()
    return re.search(r'^(?:[⚠✔] \[\d+/\d+\] (?:Replayed|Built) \S|Build completed successfully)', text, re.M) is not None


def read_baseline():
    base = collections.Counter()
    if os.path.exists(BASELINE):
        for line in open(BASELINE, encoding='utf8'):
            if line.strip() and not line.startswith('#'):
                kind, path, n = line.rstrip('\n').split('\t')
                base[kind, path] = int(n)
    return base


HEAD = ('/-\nCopyright (c) 2026 Pat Lank. All rights reserved.\nReleased under Apache 2.0 license as '
        'described in the file LICENSE.\nAuthors: Pat Lank\n-/\n')
DOC = '\n/-! # A title -/\n'
NOTE = NOTICES[0] + 'x:\nS/A.lean\nReleased under Apache 2.0 license.\nChanged by Pat Lank: names.\n-/\nmodule\n'
SELF_FILES = {
    'scripts/axiommath/spaces-imports.txt': '# listed\nAx.A\n',
    'library/Ax/A.lean': NOTE + 'import Mathlib.Tactic\n',
    'library/Ax/C.lean': NOTE + 'public import Ax.A\n',
    'library/lean/DerivedCategoriesAndAlgebraicGeometry.lean': HEAD + 'import A\n' + DOC,
    'library/lean/DerivedCategoriesAndAlgebraicGeometrySpaces.lean': HEAD + 'import DerivedCategoriesAndAlgebraicGeometry\nimport B\n' + DOC,
    'library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean': HEAD + 'import DerivedCategoriesAndAlgebraicGeometrySpaces\nimport C\n' + DOC,
    'library/A.lean': HEAD + 'import Mathlib.Tactic\n' + DOC,
    'library/B.lean': HEAD + 'import A\nimport Ax.A\n' + DOC,
    'library/C.lean': HEAD + 'module\n\npublic import B\nimport all Ax.C\n' + DOC,
    'test/T.lean': HEAD + 'import DerivedCategoriesAndAlgebraicGeometry\n' + DOC,
    'test/S.lean': HEAD + 'import DerivedCategoriesAndAlgebraicGeometry\n' + DOC,
    'test/TagsFull.lean': HEAD + 'import DerivedCategoriesAndAlgebraicGeometryFull\n' + DOC,
    'test/Comparator/Full/P.lean': HEAD + 'import C\n' + DOC,
    'lakefile.toml': '[[lean_lib]]\nname = "test"\nglobs = ["T"]\n'
                     '[[lean_lib]]\nname = "Solutions"\nglobs = ["Comparator.Full.+"]\n',
    'scripts/verify_all.sh': '# test/U.lean\nlean test/S.lean\n',
    'scripts/check_statements.sh': '',
}


def self_test():
    """Each planted defect is the one finding of a clean tree changed at one place."""
    a, b = SELF_FILES['library/A.lean'], SELF_FILES['library/B.lean']
    full, part = (f'library/lean/DerivedCategoriesAndAlgebraicGeometryFull{x}.lean' for x in ('', '/X'))
    cases = [
        ('clean tree', {}, {}),
        ('no header', {'library/A.lean': a[a.index('import'):]}, {'header': 1}),
        ('no module docstring', {'library/A.lean': HEAD + 'import Mathlib.Tactic\n'}, {'module-docstring': 1}),
        ('long file', {'library/A.lean': a + '\n' * 1501}, {'file-length': 1}),
        ('backward option', {'library/A.lean': a + 'set_option backward.x true\n'}, {'backward-option': 1}),
        ('unsafe reducibility', {'library/A.lean': a + 'set_option allowUnsafeReducibility true\n'},
         {'allowUnsafeReducibility': 1}),
        ('heartbeats', {'library/A.lean': a + 'set_option maxHeartbeats 1 in\n'
                        'set_option synthInstance.maxHeartbeats 1 in\n'}, {'maxHeartbeats': 2}),
        ('recursion depth', {'library/A.lean': a + 'set_option maxRecDepth 8000 in\n'}, {'maxRecDepth': 1}),
        ('commands in the library', {'library/A.lean': a + '#print axioms a\nopen A in\n#check_failure a\n'
                                     'set_option pp.all true in #lint\n'}, {'command': 3}),
        ('a command in a file of `test/`', {'test/T.lean': SELF_FILES['test/T.lean'] + '#print axioms a\n'}, {}),
        ('module in no root', {'library/D.lean': HEAD + DOC}, {'root-import': 1}),
        ('module in two roots', {'library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean': SELF_FILES['library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean'].replace(
            'import C', 'import B\nimport C')}, {'root-import': 1}),
        ('a divided root', {full: HEAD + 'import DerivedCategoriesAndAlgebraicGeometry\nimport '
                            'DerivedCategoriesAndAlgebraicGeometryFull.X\n' + DOC, part: SELF_FILES[full]}, {}),
        ('a file of a divided root that is not imported', {part: HEAD + DOC}, {'root-import': 1}),
        ('two files of one module', {'test/A.lean': HEAD + DOC}, {'module-name': 1, 'test-not-run': 1}),
        ('unknown entry', {'Extra/x.txt': ''}, {'layer': 1}),
        ('test that a comment names', {'test/U.lean': HEAD + DOC}, {'test-not-run': 1}),
        ('test that no script names', {'scripts/verify_all.sh': ''}, {'test-not-run': 1}),
        ('test in no library', {'lakefile.toml': '[[lean_lib]]\nname = "test"\n'}, {'test-not-run': 2}),
    ]
    for word in ('import', 'public import', 'import all', 'public meta import'):
        for what, module in (('a test', 'T'), ('a root', 'DerivedCategoriesAndAlgebraicGeometry'),
                             ('a higher tier', 'B'), ('AxiomMath in the first tier', 'Ax.A')):
            cases.append((f'`{word}` of {what}', {'library/A.lean': a.replace(
                'import Mathlib.Tactic', f'{word} {module}')}, {'layer': 1}))
    cases.append(('AxiomMath module not listed', {'library/B.lean': b.replace(
        'Ax.A', 'Ax.C')}, {'layer': 1}))
    axiom = SELF_FILES['library/Ax/A.lean']
    cases += [('a taken file that does not say it was changed', {'library/Ax/A.lean': axiom.replace('Changed', 'Read')},
               {'taken': 1}),
              ('a taken file whose path is broken', {'library/Ax/A.lean': axiom.replace('S/A.lean', 'S/\nA.lean')}, {}),
              ('a taken file with half its path', {'library/Ax/A.lean': axiom.replace('S/A.lean', 'S/')}, {'taken': 1}),
              ('a taken file without its origin', {'library/Ax/A.lean': axiom.replace('S/A.lean\n', '')}, {'taken': 1}),
              ('a taken file without its notice', {'library/Ax/A.lean': axiom[axiom.index('module'):]},
               {'header': 1, 'module-docstring': 1, 'root-import': 1, 'layer': 1}),
              ('a taken file that nothing needs', {'library/C.lean': SELF_FILES['library/C.lean'].replace(
                  'import all Ax.C\n', '')}, {'taken': 1}),
              ('a taken file that imports ours', {'library/Ax/A.lean': axiom + 'import A\n'}, {}),
              ('a taken file that imports a root', {
                  'library/Ax/A.lean': axiom + 'import DerivedCategoriesAndAlgebraicGeometry\n'}, {'layer': 1}),
              ('a taken file that imports a test', {'library/Ax/A.lean': axiom + 'import T\n'}, {'layer': 1})]
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        for k, (name, changes, want) in enumerate(cases):
            root, files = os.path.join(tmp, str(k)), dict(SELF_FILES, **changes)
            for path, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(root, path)), exist_ok=True)
                with open(os.path.join(root, path), 'w', encoding='utf8') as out:
                    out.write(text)
            got = collections.Counter()
            for (kind, _), n in source_findings(list(files), root).items():
                got[kind] += n
            if dict(got) != want:
                failures += 1
                print(f'FAIL {name}: {dict(got)}, expected {want}')
        logs = {'': False, 'error: build failed\n': False, 'Build completed successfully (3 jobs).\n': True,
                '⚠ [1/2] Replayed A\nwarning: library/A.lean:1:1: w `linter.x` has been deprecated\n': True}
        for k, (text, want) in enumerate(logs.items()):
            log = os.path.join(tmp, f'{k}.log')
            with open(log, 'w', encoding='utf8') as out:
                out.write(text)
            if is_build_log(log) != want or sum(warning_findings([log])[0].values()) != text.count('warning:'):
                failures += 1
                print(f'FAIL log {text!r}')
        # the same warnings in a file taken from AxiomMath and in one of ours
        log, path = os.path.join(tmp, 'taken.log'), 'library/Ax/A.lean'
        for kind in (*LEFT_OUT, 'linter.unusedVariables'):
            with open(log, 'w', encoding='utf8') as out:
                out.write(f'⚠ [1/2] Built Ax.A\nwarning: {path}:1:1: w\n\nNote: This linter can be disabled '
                          f'with `set_option {kind} false`\n')
            for taken in ({path}, set()):
                want = {} if taken and kind in LEFT_OUT else {('warning:' + kind, path): 1}
                if dict(warning_findings([log], taken)[0]) != want:
                    failures += 1
                    print(f'FAIL {kind} in ' + ('a taken file' if taken else 'a file of ours'))
        # `sorry` and a missing `module` in a statement, a solution and a module of ours
        for path, left in (('preprints/P.lean', set()), ('test/Comparator/Full/P.lean', {'sorry'}),
                           ('library/A.lean', {'sorry', 'module-system-import'})):
            with open(log, 'w', encoding='utf8') as out:
                out.write(f'⚠ [1/2] Built A\nwarning: {path}:1:1: declaration uses `sorry`\n'
                          f'warning: {path}: a module which is designed for use with the module system\n')
            if dict(warning_findings([log])[0]) != {('warning:' + kind, path): 1 for kind in left}:
                failures += 1
                print(f'FAIL by design in {path}')
    print('check_gates self-test: ' + ('ok' if not failures else f'{failures} failure(s)'))
    return failures == 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--log', action='append', default=[], help='a Lake build log')
    ap.add_argument('--update', action='store_true', help='record the current findings')
    ap.add_argument('--self-test', action='store_true', help='plant a finding of each kind')
    args = ap.parse_args()
    if args.self_test:
        return 0 if self_test() else 1
    files = git_files()
    faults = [] if any(f.endswith('.lean') for f in files) else ['git lists no Lean file']
    faults += [f'{log}: not the log of a build' for log in args.log if not is_build_log(log)]
    if faults:
        print(*faults, sep='\n')
        print('check_gates: nothing was compared')
        return 1
    found = source_findings(files)
    warnings, seen = warning_findings(args.log, taken_files())
    found.update(warnings)
    base = read_baseline()
    if args.update:
        # warnings of files that no log mentions are kept, since their library was not built
        keep = {k: n for k, n in base.items() if k[0].startswith('warning:') and k[1] not in seen
                and os.path.exists(os.path.join(ROOT, k[1]))}
        found.update(keep)
        with open(BASELINE, 'w', encoding='utf8') as out:
            out.write('# The findings of scripts/check_gates.py in code written before the gates '
                      '(kind, file, count).\n# Only shrinks (AGENTS.md, hard rule 4); '
                      'regenerate with `scripts/check_gates.py --update --log …`.\n')
            for (kind, path), n in sorted(found.items()):
                out.write(f'{kind}\t{path}\t{n}\n')
        print(f'check_gates: recorded {sum(found.values())} finding(s) in '
              f'{os.path.relpath(BASELINE, ROOT)}')
        return 0
    new, fewer = [], []
    for key in sorted(set(found) | set(base)):
        kind, path = key
        if (kind.startswith('warning:') and path not in seen
                and os.path.exists(os.path.join(ROOT, path))):
            continue
        cur, old = found.get(key, 0), base.get(key, 0)
        if cur > old:
            new.append(f'{path}: {kind}: {cur} (baseline {old})')
        elif cur < old:
            fewer.append(f'{path}: {kind}: {cur} (baseline {old})')
    for line in new:
        print('new finding:', line)
    for line in fewer:
        print('below the baseline (shrink it with --update):', line)
    total = sum(n for (k, p), n in found.items() if not k.startswith('warning:') or p in seen)
    print(f'check_gates: {len(new)} new finding(s), {len(fewer)} count(s) below the baseline, '
          f'{total} finding(s) in all')
    return 1 if new else 0


if __name__ == '__main__':
    sys.exit(main())
