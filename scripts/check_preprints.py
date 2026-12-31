#!/usr/bin/env python3
"""The statement-vocabulary check of `preprints/` and the comparator (AGENTS.md, "Checks").

    python3 scripts/check_preprints.py
    python3 scripts/check_preprints.py --self-test
    python3 scripts/check_preprints.py --help

`preprints/<KEY>.lean` states the numbered results of the source `KEY` with `sorry`, against the
definitions of the `Defs.lean` files of `library/`; Lake's comparator, configured by
`comparator/<KEY>.json`, checks that the solution module `test/Comparator/<KEY>.lean`
proves each of them.  A statement whose proof needs AxiomMath is in the challenge of its tier
instead: `preprints/Spaces/<KEY>.lean` (the modules of `DerivedCategoriesAndAlgebraicGeometrySpaces`), with
`comparator/Spaces/<KEY>.json` and `test/Comparator/Spaces/<KEY>.lean`, and likewise
`Full/` (`DerivedCategoriesAndAlgebraicGeometryFull`).  This script checks, without a build, that

1. a file of `preprints/` imports only Mathlib, the files taken from
   AxiomMath and modules `….Defs`, and such a module is imported by the
   root of a tier (`library/lean/DerivedCategoriesAndAlgebraicGeometry.lean`, `library/lean/DerivedCategoriesAndAlgebraicGeometrySpaces.lean`, `library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean`) no
   higher than the challenge's own, so that a challenge needs no build beyond its tier; a
   challenge or a solution in which no import is found is reported;
2. a `Defs.lean` of `library/` declares no theorem or lemma: it holds definitions only;
   the libraries `preprints` and `DerivedCategoriesAndAlgebraicGeometryComparator` of `lakefile.toml` list exactly the
   Mathlib-tier challenges and solutions (a Lake glob would take the tier folders too), and
   each tier `T` of `Spaces`, `Full` whose folder `preprints/T/` exists has the libraries
   `preprintsT` and `DerivedCategoriesAndAlgebraicGeometryComparatorT` with the globs `preprints.T.+` and
   `Comparator.T.+`, while a tier without that folder has neither (Lake
   cannot build a glob over a missing folder);
3. in each tier (`T` empty, `Spaces/` or `Full/`), `comparator/T<KEY>.json` exists for each
   `preprints/T<KEY>.lean` and conversely; it names the challenge module `preprints.<T.KEY>`, the
   solution module `Comparator.<T.KEY>`, the axioms `propext`,
   `Classical.choice`, `Quot.sound`, and exactly the theorems of `preprints/T<KEY>.lean`; the
   solution module declares the same theorems, itself or in the modules of the folder
   `test/Comparator/T<KEY>/` that it imports, each once; every file of that folder is
   imported by the solution module;
   the solution module and each file of the folder import first what the challenge imports, in the same
   order, so that instance search finds the same instances and a name that two modules declare, with one
   statement and two proofs, stands for the same one on both sides (Lean keeps the last one imported, and
   the comparator compares the proofs on which a statement rests); what a further import of the solution
   still changes, `scripts/check_challenge_terms.py` finds on a built tree;
4. there is a challenge and a source, and every numbered result of a source of `sources.toml` with its TeX in the repository, whose
   formalization is not `"planned"`, is stated in exactly one of the challenges of `KEY`
   (`preprints/<KEY>.lean`, `preprints/Spaces/<KEY>.lean`, `preprints/Full/<KEY>.lean`) or listed
   in `preprints/<KEY>.todo`, and not both.  A result with labelled items counts item by item; a
   result is stated when a theorem is named by its label (or an item's label) with `:` and `-`
   written `_`, or, for a result without a label, by its kind and number with `.` written `_`
   (`remark_4_9`), possibly followed by `_` and the name of a part; where the names of several
   labels begin that of a theorem, it counts for the longest; a result without a label is
   listed by its number.  Definitions, setups, notation, numbered equations and questions are not
   counted.  Every theorem of a challenge of `KEY` is named after a label of the source;
5. a line of `preprints/<KEY>.todo` (`#` starts a comment) is a label or number of the source, or
   the theorem name of one part of a result whose other parts are stated (`remark_5_1_only_if`),
   a tab, a reason, and optionally a tab and a note; such a part is not itself stated.  The reasons are
   * `open`: no declaration of the library carries the statement as printed;
   * `ready`: a declaration carries it, and its statement is not written in `preprints/` yet;
   * `nothing to state`: a remark, or a part of one, that asserts no mathematical statement
     (commentary, a citation, an announcement);
   * `definition`: an environment that only recalls a definition.

It also lists, as notes, the imports of the `Defs.lean` files of `library/` that are not
Mathlib, AxiomMath, `Defs.lean` files or `Preliminaries.Tags.Attribute`: what lies below a `Defs.lean` is vocabulary of the
statements too.

Exit 1 if anything other than a note is reported.
"""
import json
import os
import re
import sys
import tempfile
import tomllib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_gates import imports as module_imports, module, source, taken_files  # noqa: E402
from source_table import tex_results  # noqa: E402
from verify_sources import strip  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
MATHLIB = re.compile(r'Mathlib(?:\..+)?')
IMPORT_OK = re.compile(MATHLIB.pattern + r'|(?:\w+\.)+Defs')
# `Preliminaries/Tags/Attribute.lean` defines the attribute `paper` and no mathematics.
DEFS_IMPORT_OK = re.compile(IMPORT_OK.pattern + r'|Preliminaries\.Tags\.Attribute')
TIERS = ('', 'Spaces/', 'Full/')
ROOTS = {'': 'library/lean/DerivedCategoriesAndAlgebraicGeometry.lean', 'Spaces/': 'library/lean/DerivedCategoriesAndAlgebraicGeometrySpaces.lean', 'Full/': 'library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean'}
NOT_COUNTED = {'definition', 'setup', 'notation', 'equation', 'question'}
REASON = re.compile(r'open|ready|nothing to state|definition')
THEOREM = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma)\s+([\w.'«»]+)",
                     re.M)


def read(root, path):
    with open(os.path.join(root, path), encoding='utf8') as handle:
        return handle.read()


def lean_files(root, top):
    for base, _, names in os.walk(os.path.join(root, top)):
        for name in sorted(names):
            if name.endswith('.lean'):
                yield os.path.relpath(os.path.join(base, name), root)


def theorems(code):
    """The theorems and lemmas of the comment-free Lean text `code`, with their namespaces."""
    out, stack = [], []
    for line in code.split('\n'):
        m = re.match(r'\s*namespace\s+([\w.]+)', line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r'\s*end\s+([\w.]+)\s*$', line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = THEOREM.match(line)
        if m:
            out.append('.'.join(stack + [m.group(2)]))
    return out


def lean_name(label):
    return re.sub(r'[:\-]', '_', label)


def unit_name(unit, result):
    """The theorem name of a counted unit: its label, or the kind and number of an unlabelled result."""
    if unit == result.number and not result.label:
        return f'{result.kind}_{unit.replace(".", "_")}'
    return lean_name(unit)


def imports(root, path):
    return module_imports(read(root, path))


def module_tiers(root):
    """The tier of each module imported by a root of `ROOTS`: the lowest root importing it."""
    tiers = {}
    for tier in reversed(TIERS):
        if os.path.exists(os.path.join(root, ROOTS[tier])):
            files, folder = [ROOTS[tier]], ROOTS[tier][:-len('.lean')]
            if os.path.isdir(os.path.join(root, folder)):      # a root divided into several files
                files += lean_files(root, folder)
            tiers.update((mod, tier) for f in files for mod in imports(root, f))
    return tiers


def check_imports(root):
    problems = []
    tiers = module_tiers(root)
    taken = set(map(module, taken_files(root)))
    for f in lean_files(root, 'preprints'):
        rel = os.path.relpath(f, 'preprints')
        own = next((t for t in reversed(TIERS) if t and rel.startswith(t)), '')
        mods = imports(root, f)
        if not mods:
            problems.append(f'{f}: no import was found')
        for mod in mods:
            if mod in taken:
                continue
            if not IMPORT_OK.fullmatch(mod):
                problems.append(f'{f}: imports `{mod}`, which is not Mathlib, AxiomMath or a Defs module')
            elif not MATHLIB.fullmatch(mod):
                tier = tiers.get(mod)
                if tier is None:
                    problems.append(f'{f}: imports `{mod}`, which no root of {sorted(ROOTS.values())} '
                                    'imports')
                elif TIERS.index(tier) > TIERS.index(own):
                    problems.append(f'{f}: imports `{mod}`, a module of {ROOTS[tier]}, above the '
                                    f'tier of the challenge ({ROOTS[own]})')
    return problems


def check_defs(root):
    problems, taken = [], taken_files(root)
    for f in lean_files(root, 'library'):
        if os.path.basename(f) == 'Defs.lean' and f not in taken:
            for m in THEOREM.finditer(strip(read(root, f))):
                problems.append(f'{f}: declares the {m.group(1)} `{m.group(2)}`; a Defs.lean holds '
                                'definitions only')
    return problems


def check_defs_imports(root):
    """The imports of the `Defs.lean` files that are not Mathlib, AxiomMath or `Defs.lean` files.

    `Preliminaries.Tags.Attribute` is allowed.  Every `Defs.lean` is checked, so by induction nothing else lies below one."""
    taken = taken_files(root)
    modules = set(map(module, taken))
    return [f'{f}: imports `{mod}`, which is not Mathlib, AxiomMath or a Defs module'
            for f in lean_files(root, 'library') if os.path.basename(f) == 'Defs.lean' and f not in taken
            for mod in imports(root, f) if mod not in modules and not DEFS_IMPORT_OK.fullmatch(mod)]


def names_in(root, folder, suffix):
    folder = os.path.join(root, folder)
    if not os.path.isdir(folder):
        return []
    return sorted(n[:-len(suffix)] for n in os.listdir(folder) if n.endswith(suffix))


def preprint_keys(root, tier=''):
    """The keys with a challenge in the tier `tier` ('' for Mathlib alone, or a TIERS folder)."""
    return names_in(root, f'preprints/{tier}', '.lean')


def solution_parts(root, solution):
    """The files of the folder of a solution, `solution` without `.lean`: those that the solution
    module imports, and the others."""
    folder = solution[:-len('.lean')]
    imported = {source(mod, root) for mod in imports(root, solution)}
    files = sorted(lean_files(root, folder))
    return [f for f in files if f in imported], [f for f in files if f not in imported]


def check_comparator(root):
    problems = []
    for tier in TIERS:
        problems += check_comparator_tier(root, tier)
    return problems


def check_comparator_tier(root, tier):
    problems = []
    keys = preprint_keys(root, tier)
    configs = names_in(root, f'comparator/{tier}', '.json')
    module = tier.replace('/', '.')
    for key in sorted(set(configs) - set(keys)):
        problems.append(f'comparator/{tier}{key}.json: there is no preprints/{tier}{key}.lean')
    for key in keys:
        path = f'comparator/{tier}{key}.json'
        challenge = f'preprints/{tier}{key}.lean'
        if key not in configs:
            problems.append(f'{challenge}: there is no {path}')
            continue
        try:
            config = json.loads(read(root, path))
        except json.JSONDecodeError as error:
            problems.append(f'{path}: {error}')
            continue
        want = {'challenge_module': f'preprints.{module}{key}',
                'solution_module': f'Comparator.{module}{key}',
                'permitted_axioms': sorted(AXIOMS)}
        for field, value in want.items():
            got = config.get(field)
            if (sorted(got) if field == 'permitted_axioms' and isinstance(got, list) else got) != value:
                problems.append(f'{path}: `{field}` is {config.get(field)!r}, expected {value!r}')
        stated = theorems(strip(read(root, challenge)))
        names = config.get('theorem_names', [])
        for name in sorted(set(stated) - set(names)):
            problems.append(f'{path}: does not name the theorem `{name}` of {challenge}')
        for name in sorted(set(names) - set(stated)):
            problems.append(f'{path}: names `{name}`, which {challenge} does not state')
        solution = f'test/Comparator/{tier}{key}.lean'
        if not os.path.exists(os.path.join(root, solution)):
            problems.append(f'{path}: there is no {solution}')
            continue
        for part in [solution] + sorted(lean_files(root, solution[:-len('.lean')])):
            if os.path.exists(os.path.join(root, part)) and not imports(root, part):
                problems.append(f'{part}: no import was found')
        parts, unimported = solution_parts(root, solution)
        first = imports(root, challenge)
        for part in [solution, *parts]:
            loaded = imports(root, part)
            if loaded and loaded[:len(first)] != first:
                problems.append(f'{part}: does not begin with the imports of {challenge}, in their order')
        for part in unimported:
            problems.append(f'{part}: is not imported by {solution}')
        declared = [name for part in [solution, *parts] for name in theorems(strip(read(root, part)))]
        for name in sorted({name for name in declared if declared.count(name) > 1}):
            problems.append(f'{solution}: `{name}` is declared twice in the solution')
        if sorted(set(declared)) != sorted(stated):
            problems.append(f'{solution}: does not declare exactly the theorems of {challenge}')
    return problems


def units(results):
    """The counted units of a source: (label or number, result, its own label or None)."""
    for r in results:
        if r.kind in NOT_COUNTED:
            continue
        for unit in (list(r.items) or [r.label or r.number]):
            yield unit, r


def check_coverage(root):
    problems = []
    sources = {key: source for key, source in tomllib.loads(read(root, 'sources.toml')).items()
               if 'tex' in source and source.get('formalization') not in ('planned', 'cited')}
    if not sources:
        problems.append('sources.toml: registers no formalized source with its TeX')
    if not any(lean_files(root, 'preprints')):
        problems.append('preprints/: there is no challenge')
    for key, source in sorted(sources.items()):
        results = tex_results(read(root, source['tex']))
        known = {r.number for r in results} | {r.label for r in results if r.label} | \
            {item for r in results for item in r.items}
        lean = f'the challenges of [{key}]'
        stated, where = [], {}
        for tier in TIERS:
            path = f'preprints/{tier}{key}.lean'
            if not os.path.exists(os.path.join(root, path)):
                continue
            for n in theorems(strip(read(root, path))):
                name = n.split('.', 1)[1] if n.startswith(key + '.') else n
                if name in where:
                    problems.append(f'{path}: the theorem `{name}` is stated in {where[name]} too')
                where[name] = path
                stated.append(name)
        named = {lean_name(x) for r in results for x in [r.label, *r.items] if x} | \
            {unit_name(r.number, r) for r in results if not r.label}
        stated_units = set()  # each theorem counts for the longest name that begins its own
        for name in stated:
            unit = max((n for n in named if name == n or name.startswith(n + '_')), key=len, default=None)
            stated_units.add(unit)
            if unit is None:
                problems.append(f'{lean}: the theorem `{name}` is not named after a label of [{key}]')
        unit_names = {unit_name(unit, r) for unit, r in units(results)}
        todo_path = f'preprints/{key}.todo'
        todo = {}
        if os.path.exists(os.path.join(root, todo_path)):
            for k, line in enumerate(read(root, todo_path).split('\n'), 1):
                if not line.strip() or line.startswith('#'):
                    continue
                fields = line.split('\t')
                if len(fields) < 2 or not REASON.fullmatch(fields[1]):
                    problems.append(f'{todo_path}:{k}: not "label, tab, reason" with the reason '
                                    '`open`, `ready`, `nothing to state` or `definition`')
                    continue
                if fields[0] not in known:
                    if not any(fields[0].startswith(n + '_') for n in unit_names):
                        problems.append(f'{todo_path}:{k}: `{fields[0]}` is not a label, number or part '
                                        f'of a result of [{key}]')
                    elif fields[0] in stated:
                        problems.append(f'{todo_path}:{k}: `{fields[0]}` is stated in {lean} and listed')
                if fields[0] in todo:
                    problems.append(f'{todo_path}:{k}: `{fields[0]}` is listed twice')
                todo[fields[0]] = k
        for unit, r in units(results):
            done = unit_name(unit, r) in stated_units or \
                (r.label is not None and lean_name(r.label) in stated_units)
            listed = unit in todo or (r.label in todo and r.label != unit)
            if done and listed:
                problems.append(f'{todo_path}: {r.name()} (`{unit}`) is stated in {lean} and listed')
            elif not done and not listed:
                problems.append(f'[{key}] {r.name()} (`{unit}`): neither stated in {lean} nor '
                                f'listed in {todo_path}')
    return problems


def check_lakefile(root):
    """The Mathlib-tier libraries of `lakefile.toml` name exactly the Mathlib-tier modules, and
    each higher tier has its pair of libraries exactly when its folder of `preprints/` exists."""
    if not os.path.exists(os.path.join(root, 'lakefile.toml')):
        return []
    libs = {lib.get('name'): lib for lib in tomllib.loads(read(root, 'lakefile.toml')).get('lean_lib', [])}
    keys = preprint_keys(root)
    problems = []
    for name, prefix in [('preprints', 'preprints'), ('DerivedCategoriesAndAlgebraicGeometryComparator', 'Comparator')]:
        want = sorted(f'{prefix}.{key}' for key in keys)
        got = sorted(libs.get(name, {}).get('globs', []))
        if got != want:
            problems.append(f'lakefile.toml: the library `{name}` has the globs {got}, expected {want}')
    for tier in TIERS[1:]:
        t = tier.rstrip('/')
        present = os.path.isdir(os.path.join(root, 'preprints', t))
        for name, prefix in [(f'preprints{t}', 'preprints'),
                             (f'DerivedCategoriesAndAlgebraicGeometryComparator{t}', 'Comparator')]:
            if not present:
                if name in libs:
                    problems.append(f'lakefile.toml: the library `{name}` is listed, but '
                                    f'`preprints/{t}/` does not exist')
                continue
            want = [f'{prefix}.{t}.+']
            got = libs.get(name, {}).get('globs')
            if got != want:
                problems.append(f'lakefile.toml: the library `{name}` has the globs {got}, expected {want}')
    return problems


def check(root):
    return check_imports(root) + check_defs(root) + check_lakefile(root) + check_comparator(root) + \
        check_coverage(root)


SELF_TEX = r"""
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{remark}[theorem]{Remark}
\section{S}
\begin{theorem}\label{thm:a} x \end{theorem}
\begin{lemma}\label{lem:b} \begin{enumerate} \item \label{lem:b1} y \item \label{lem:b2} z
\end{enumerate} \end{lemma}
\begin{definition}\label{def:c} w \end{definition}
\begin{remark} v \end{remark}
"""

SELF_FILES = {
    'sources.toml': '[P]\ntex = "manuscripts/P/main.tex"\n[Q]\ntex = "manuscripts/P/main.tex"\n'
                    'formalization = "planned"\n',
    'manuscripts/P/main.tex': SELF_TEX,
    'library/Sub/Defs.lean': 'import Mathlib.Tactic\n/-- d -/\ndef foo : Nat := 0\n',
    'preprints/P.lean': 'import Sub.Defs\nimport Mathlib.Tactic\nnamespace P\n'
                        '/-- t -/\ntheorem thm_a : True := by\n  sorry\n'
                        'theorem lem_b1_first : True := by\n  sorry\nend P\n',
    'test/Comparator/P.lean': 'import Sub.Defs\nimport Mathlib.Tactic\n'
                                          'import Sub.Basic\nnamespace P\n'
                                          'theorem thm_a : True := trivial\n'
                                          'theorem lem_b1_first : True := trivial\nend P\n',
    'library/Ax/A.lean': '/-\nFrom AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit x:\n-/\n',
    'comparator/P.json': json.dumps({'challenge_module': 'preprints.P',
                                     'solution_module': 'Comparator.P',
                                     'theorem_names': ['P.thm_a', 'P.lem_b1_first'],
                                     'permitted_axioms': AXIOMS}),
    'preprints/P.todo': '# comment\nlem:b2\tdefinition\tnote\n1.4\topen\n',
    'library/lean/DerivedCategoriesAndAlgebraicGeometry.lean': 'import Sub.Defs\nimport Sub.Basic\n',
    'library/lean/DerivedCategoriesAndAlgebraicGeometrySpaces.lean': 'import DerivedCategoriesAndAlgebraicGeometry\nimport Space.Defs\n',
}


def self_test():
    failures = 0

    def run_notes(name, changes, want):
        run(name, changes, want, check_defs_imports)

    def run(name, changes, want, check=check):
        nonlocal failures
        with tempfile.TemporaryDirectory() as root:
            files = dict(SELF_FILES)
            files.update(changes)
            for path, text in files.items():
                if text is None:
                    continue
                os.makedirs(os.path.dirname(os.path.join(root, path)), exist_ok=True)
                with open(os.path.join(root, path), 'w', encoding='utf8') as handle:
                    handle.write(text)
            got = check(root)
        if len(got) != want:
            failures += 1
            print(f'FAIL {name}: {len(got)} problem(s), expected {want}: {got}')

    lean, todo = SELF_FILES['preprints/P.lean'], SELF_FILES['preprints/P.todo']
    basic = 'import Sub.Basic\n'
    first = 'import Sub.Defs\nimport Mathlib.Tactic\n'
    solution = SELF_FILES['test/Comparator/P.lean']
    run('clean tree', {}, 0)
    # The solution does not begin with this import either.
    run('import of the library', {'preprints/P.lean': basic + lean}, 2)
    run('import of the library, in the solution too',
        {'preprints/P.lean': basic + lean, 'test/Comparator/P.lean': basic + solution}, 1)
    for name, order in (('after another', basic + first), ('in another order', '\n'.join(
            reversed(first.split('\n'))).lstrip() + '\n' + basic), ('lacking', basic)):
        run(f'imports of the challenge {name} in the solution', {
            'test/Comparator/P.lean': solution.replace(first + basic, order)}, 1)
    def as_module(text, word='public import'):
        """The file `text` in the module system, its imports with `word`."""
        text = 'module\n\n' + re.sub(r'^import', word, text, flags=re.M)
        return text.replace('namespace P', '@[expose] public section\n\nnamespace P', 1)

    modules = {f: as_module(SELF_FILES[f]) for f in SELF_FILES if f.endswith('.lean')}
    run('tree of modules', modules, 0)
    for word in ('public import', 'meta import', 'public meta import', 'import all'):
        run(f'`{word}` of the library', dict(modules, **{'preprints/P.lean': as_module(basic + lean, word)}), 2)
    run('challenge without an import', {'preprints/P.lean': re.sub('^import.*\n', '', lean, flags=re.M)}, 1)
    run('no source', {'sources.toml': '[Q]\ntex = "manuscripts/P/main.tex"\nformalization = "planned"\n'}, 1)
    run('nothing at all', {f: None if f.startswith(('preprints/', 'comparator/')) else ''
                           for f in SELF_FILES}, 2)
    run('solution without an import', {'test/Comparator/P.lean': re.sub(
        '^import.*\n', '', SELF_FILES['test/Comparator/P.lean'], flags=re.M)}, 1)
    run_notes('Defs that is a module and imports the library',
              {'library/Other/Defs.lean': 'module\n\npublic import Sub.Basic\n'}, 1)
    run('theorem in Defs.lean', {'library/Sub/Defs.lean': 'theorem foo_eq : True := trivial\n'}, 1)
    run('comment in Defs.lean', {'library/Sub/Defs.lean': '/-- theorem x -/\ndef y : Nat := 0\n'}, 0)
    run('theorem missing from the configuration',
        {'comparator/P.json': SELF_FILES['comparator/P.json'].replace(', "P.lem_b1_first"', '')}, 1)
    run('wrong axioms', {'comparator/P.json': SELF_FILES['comparator/P.json'].replace(
        ', "Quot.sound"', '')}, 1)
    run('no configuration', {'comparator/P.json': None}, 1)
    run('solution lacks a theorem', {'test/Comparator/P.lean':
                                     first + 'namespace P\ntheorem thm_a : True := trivial\nend P\n'}, 1)
    folder = {'test/Comparator/P.lean': first + 'import Comparator.P.First\n'
                                                    'import Comparator.P.Second\n',
              'test/Comparator/P/First.lean':
                  first + basic + 'namespace P\ntheorem thm_a : True := trivial\nend P\n',
              'test/Comparator/P/Second.lean':
                  first + basic + 'namespace P\ntheorem lem_b1_first : True := trivial\nend P\n'}
    run('solution in modules of its folder', folder, 0)
    run('imports of the challenge lacking in a file of the folder', dict(folder, **{
        'test/Comparator/P/Second.lean':
            folder['test/Comparator/P/Second.lean'].replace(first, '')}), 1)
    run('solution folder lacks a theorem',
        dict(folder, **{'test/Comparator/P/Second.lean': first + basic + 'namespace P\nend P\n'}), 1)
    run('theorem declared twice in a solution', dict(folder, **{
        'test/Comparator/P/Second.lean': solution}), 1)
    run('file of a solution folder not imported', dict(folder, **{
        'test/Comparator/P.lean': solution,
        'test/Comparator/P/First.lean': None,
        'test/Comparator/P/Second.lean': basic + 'namespace P\nend P\n'}), 1)
    run('result neither stated nor listed', {'preprints/P.todo': todo.replace('1.4\topen\n', '')}, 1)
    run('result stated and listed', {'preprints/P.todo': todo + 'thm:a\topen\n'}, 1)
    run('bad reason', {'preprints/P.todo': todo.replace('definition', 'later')}, 2)
    run('reason ready', {'preprints/P.todo': todo.replace('definition', 'ready')}, 0)
    run('unknown label', {'preprints/P.todo': todo + 'lem:zz\topen\n'}, 1)
    run('theorem not named after a label',
        {'preprints/P.lean': lean.replace('thm_a', 'thm_z'),
         'test/Comparator/P.lean':
             SELF_FILES['test/Comparator/P.lean'].replace('thm_a', 'thm_z'),
         'comparator/P.json': SELF_FILES['comparator/P.json'].replace('thm_a', 'thm_z')}, 2)
    named = {'preprints/P.lean': lean.replace('end P', 'theorem remark_1_4_first : True := by\n  sorry\nend P'),
             'test/Comparator/P.lean': SELF_FILES['test/Comparator/P.lean']
             .replace('end P', 'theorem remark_1_4_first : True := trivial\nend P'),
             'comparator/P.json': SELF_FILES['comparator/P.json']
             .replace('"P.lem_b1_first"', '"P.lem_b1_first", "P.remark_1_4_first"'),
             'preprints/P.todo': todo.replace('1.4\topen\n', '')}
    run('unlabelled result stated by kind and number', named, 0)
    run('part of a stated result listed', dict(named, **{'preprints/P.todo': named['preprints/P.todo']
                                                         + 'remark_1_4_second\tready\n'}), 0)
    run('stated part listed', dict(named, **{'preprints/P.todo': named['preprints/P.todo']
                                             + 'remark_1_4_first\tready\n'}), 1)
    run('part of no result listed', dict(named, **{'preprints/P.todo': named['preprints/P.todo']
                                                   + 'remark_1_5_first\tready\n'}), 1)
    spaces = {'preprints/Spaces/P.lean': 'import Mathlib.Tactic\nnamespace P\n'
                                         'theorem lem_b2_second : True := by\n  sorry\nend P\n',
              'test/Comparator/Spaces/P.lean':
                  'import Mathlib.Tactic\n' + basic +
                  'namespace P\ntheorem lem_b2_second : True := trivial\nend P\n',
              'comparator/Spaces/P.json': json.dumps({
                  'challenge_module': 'preprints.Spaces.P',
                  'solution_module': 'Comparator.Spaces.P',
                  'theorem_names': ['P.lem_b2_second'], 'permitted_axioms': AXIOMS}),
              'preprints/P.todo': todo.replace('lem:b2\tdefinition\tnote\n', '')}
    run('result stated in the Spaces challenge', spaces, 0)
    run('result stated in two tiers', dict(spaces, **{'preprints/P.todo': todo}), 1)
    run('theorem stated in two tiers',
        dict(spaces, **{'preprints/Spaces/P.lean': spaces['preprints/Spaces/P.lean']
                        .replace('lem_b2_second', 'thm_a'),
                        'test/Comparator/Spaces/P.lean':
                            spaces['test/Comparator/Spaces/P.lean']
                            .replace('lem_b2_second', 'thm_a'),
                        'comparator/Spaces/P.json': spaces['comparator/Spaces/P.json']
                        .replace('lem_b2_second', 'thm_a'),
                        'preprints/P.todo': todo}), 1)
    run('Spaces configuration naming the Mathlib-tier challenge',
        dict(spaces, **{'comparator/Spaces/P.json': spaces['comparator/Spaces/P.json']
                        .replace('preprints.Spaces.P', 'preprints.P')}), 1)
    run('Spaces challenge without configuration', dict(spaces, **{'comparator/Spaces/P.json': None}), 1)
    space = 'import Space.Defs\n'
    run('Spaces challenge importing a Spaces-tier Defs',
        dict(spaces, **{f: space + spaces[f] for f in ('preprints/Spaces/P.lean',
                                                       'test/Comparator/Spaces/P.lean')}), 0)
    run('Mathlib-tier challenge importing a Spaces-tier Defs',
        {'preprints/P.lean': space + lean, 'test/Comparator/P.lean': space + solution}, 1)
    other = 'import Other.Defs\n'
    run('challenge importing a Defs of no root',
        {'preprints/P.lean': other + lean, 'test/Comparator/P.lean': other + solution}, 1)
    lakefile = ('[[lean_lib]]\nname = "preprints"\nglobs = ["preprints.P"]\n'
                '[[lean_lib]]\nname = "DerivedCategoriesAndAlgebraicGeometryComparator"\nglobs = ["Comparator.P"]\n')
    pair = {t: (f'[[lean_lib]]\nname = "preprints{t}"\nglobs = ["preprints.{t}.+"]\n'
                f'[[lean_lib]]\nname = "DerivedCategoriesAndAlgebraicGeometryComparator{t}"\n'
                f'globs = ["Comparator.{t}.+"]\n') for t in ('Spaces', 'Full')}
    run('lakefile lists the Mathlib-tier modules', {'lakefile.toml': lakefile}, 0)
    run('lakefile glob takes the tier folders',
        {'lakefile.toml': lakefile.replace('"preprints.P"', '"preprints.+"')}, 1)
    run('lakefile has the Spaces pair', dict(spaces, **{'lakefile.toml': lakefile + pair['Spaces']}), 0)
    run('lakefile lacks the Spaces pair', dict(spaces, **{'lakefile.toml': lakefile}), 2)
    run('lakefile tier glob wrong',
        dict(spaces, **{'lakefile.toml': lakefile + pair['Spaces'].replace('"preprints.Spaces.+"',
                                                                         '"preprints.Spaces.P"')}), 1)
    run('lakefile has a pair without its folder', {'lakefile.toml': lakefile + pair['Full']}, 2)
    # The labels of the items begin with that of their result: one item stated is not all of them.
    longer = {'manuscripts/P/main.tex': SELF_TEX.replace('{lem:b1}', '{lem:b-1}').replace('{lem:b2}', '{lem:b-2}'),
              **{f: SELF_FILES[f].replace('lem_b1', 'lem_b_1') for f in (
                  'preprints/P.lean', 'test/Comparator/P.lean', 'comparator/P.json')}}
    run('item listed whose label begins with that of its result',
        dict(longer, **{'preprints/P.todo': todo.replace('lem:b2', 'lem:b-2')}), 0)
    run('item neither stated nor listed whose label begins with that of its result',
        dict(longer, **{'preprints/P.todo': todo.replace('lem:b2\tdefinition\tnote\n', '')}), 1)
    run('whole result listed', {'preprints/P.todo': '# c\nlem:b\topen\n1.4\topen\n'}, 1)
    run_notes('Defs importing Mathlib and a Defs',
              {'library/Other/Defs.lean': 'import Sub.Defs\nimport Mathlib.Tactic\n'}, 0)
    run_notes('Defs importing a module of the library',
              {'library/Other/Defs.lean': 'import Sub.Basic\nimport Ax.A\n'}, 1)
    run_notes('Defs importing a Defs that imports a module of the library',
              {'library/Other/Defs.lean': 'import Sub.Defs\n',
               'library/Sub/Defs.lean': 'import Sub.Basic\n'}, 1)
    run_notes('Defs importing the attribute of the tags',
              {'library/Other/Defs.lean': 'import Preliminaries.Tags.Attribute\n'}, 0)
    run_notes('import of the library outside a Defs',
              {'library/Sub/Basic.lean': 'import Sub.Other\n'}, 0)
    print('check_preprints self-test: ' + ('ok' if not failures else f'{failures} failure(s)'))
    return failures == 0


def main(argv):
    if argv[1:] == ['--self-test']:
        return 0 if self_test() else 1
    if argv[1:] in (['--help'], ['-h']):
        print(__doc__)
        return 0
    if argv[1:]:
        print(__doc__)
        return 2
    for note in check_defs_imports(ROOT):
        print(f'note: {note}')
    problems = check(ROOT)
    for problem in problems:
        print(problem)
    print(f'check_preprints: {len(problems)} problem(s)')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
