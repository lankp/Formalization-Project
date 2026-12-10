#!/usr/bin/env python3
"""The statement-vocabulary check of `Preprints/` and the comparator (AGENTS.md, "Checks").

    python3 scripts/check_preprints.py
    python3 scripts/check_preprints.py --self-test
    python3 scripts/check_preprints.py --help

`Preprints/<KEY>.lean` states the numbered results of the source `KEY` with `sorry`, against the
definitions of the `Defs.lean` files of `FourierMukai/`; Lake's comparator, configured by
`comparator/<KEY>.json`, checks that the solution module `FourierMukaiTest/Comparator/<KEY>.lean`
proves each of them.  This script checks, without a build, that

1. a file of `Preprints/` imports only Mathlib, AxiomMath (`Stacks`, `StacksCore`,
   `StacksFrontier`) and modules `FourierMukai.….Defs`;
2. a `Defs.lean` of `FourierMukai/` declares no theorem or lemma: it holds definitions only;
3. `comparator/<KEY>.json` exists for each `Preprints/<KEY>.lean` and conversely; it names the
   challenge module `Preprints.<KEY>`, the solution module `FourierMukaiTest.Comparator.<KEY>`, the
   axioms `propext`, `Classical.choice`, `Quot.sound`, and exactly the theorems of
   `Preprints/<KEY>.lean`; the solution module declares the same theorems;
4. every numbered result of a source of `sources.toml` with its TeX in the repository, whose
   formalization is not `"planned"`, is stated in `Preprints/<KEY>.lean` or listed in
   `Preprints/<KEY>.todo`, and not both.  A result with labelled items counts item by item; a
   result is stated when a theorem is named by its label (or an item's label) with `:` and `-`
   written `_`, or, for a result without a label, by its kind and number with `.` written `_`
   (`remark_4_9`), possibly followed by `_` and the name of a part; a result without a label is
   listed by its number.  Definitions, setups, notation, numbered equations and questions are not
   counted.  Every theorem of `Preprints/<KEY>.lean` is named after a label of the source;
5. a line of `Preprints/<KEY>.todo` (`#` starts a comment) is a label or number of the source, or
   the theorem name of one part of a result whose other parts are stated (`remark_5_1_only_if`),
   a tab, a reason, and optionally a tab and a note; such a part is not itself stated.  The reasons are
   * `open`: no declaration of the library carries the statement as printed;
   * `ready`: the declaration that carries it is in a module that takes no premise, and the
     result only waits for its turn to be stated;
   * `after stage n` (`n` a stage of wave A: 1 to 8, or `S`): the declaration that carries it is
     stated in `Preprints/` after that stage.

Exit 1 if anything is reported.
"""
import json
import os
import re
import sys
import tempfile
import tomllib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from source_table import tex_results  # noqa: E402
from verify_sources import strip  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
IMPORT_OK = re.compile(r'(?:Mathlib|Stacks|StacksCore|StacksFrontier)(?:\..+)?|FourierMukai(?:\.\w+)*\.Defs')
NOT_COUNTED = {'definition', 'setup', 'notation', 'equation', 'question'}
REASON = re.compile(r'open|ready|after stage (?:[1-8]|S)')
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


def check_imports(root):
    problems = []
    for f in lean_files(root, 'Preprints'):
        for mod in re.findall(r'^import\s+(\S+)', strip(read(root, f)), re.M):
            if not IMPORT_OK.fullmatch(mod):
                problems.append(f'{f}: imports `{mod}`, which is not Mathlib, AxiomMath or a Defs module')
    return problems


def check_defs(root):
    problems = []
    for f in lean_files(root, 'FourierMukai'):
        if os.path.basename(f) == 'Defs.lean':
            for m in THEOREM.finditer(strip(read(root, f))):
                problems.append(f'{f}: declares the {m.group(1)} `{m.group(2)}`; a Defs.lean holds '
                                'definitions only')
    return problems


def preprint_keys(root):
    folder = os.path.join(root, 'Preprints')
    if not os.path.isdir(folder):
        return []
    return sorted(n[:-5] for n in os.listdir(folder) if n.endswith('.lean'))


def check_comparator(root):
    problems = []
    keys = preprint_keys(root)
    folder = os.path.join(root, 'comparator')
    configs = sorted(n[:-5] for n in os.listdir(folder) if n.endswith('.json')) \
        if os.path.isdir(folder) else []
    for key in sorted(set(configs) - set(keys)):
        problems.append(f'comparator/{key}.json: there is no Preprints/{key}.lean')
    for key in keys:
        path = f'comparator/{key}.json'
        if key not in configs:
            problems.append(f'Preprints/{key}.lean: there is no {path}')
            continue
        try:
            config = json.loads(read(root, path))
        except json.JSONDecodeError as error:
            problems.append(f'{path}: {error}')
            continue
        want = {'challenge_module': f'Preprints.{key}',
                'solution_module': f'FourierMukaiTest.Comparator.{key}',
                'permitted_axioms': sorted(AXIOMS)}
        for field, value in want.items():
            got = config.get(field)
            if (sorted(got) if field == 'permitted_axioms' and isinstance(got, list) else got) != value:
                problems.append(f'{path}: `{field}` is {config.get(field)!r}, expected {value!r}')
        stated = theorems(strip(read(root, f'Preprints/{key}.lean')))
        names = config.get('theorem_names', [])
        for name in sorted(set(stated) - set(names)):
            problems.append(f'{path}: does not name the theorem `{name}` of Preprints/{key}.lean')
        for name in sorted(set(names) - set(stated)):
            problems.append(f'{path}: names `{name}`, which Preprints/{key}.lean does not state')
        solution = f'FourierMukaiTest/Comparator/{key}.lean'
        if not os.path.exists(os.path.join(root, solution)):
            problems.append(f'{path}: there is no {solution}')
        elif sorted(theorems(strip(read(root, solution)))) != sorted(stated):
            problems.append(f'{solution}: does not declare exactly the theorems of Preprints/{key}.lean')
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
    sources = tomllib.loads(read(root, 'sources.toml'))
    for key, source in sorted(sources.items()):
        if 'tex' not in source or source.get('formalization') == 'planned':
            continue
        results = tex_results(read(root, source['tex']))
        known = {r.number for r in results} | {r.label for r in results if r.label} | \
            {item for r in results for item in r.items}
        lean = f'Preprints/{key}.lean'
        stated = []
        if os.path.exists(os.path.join(root, lean)):
            stated = [n.split('.', 1)[1] if n.startswith(key + '.') else n
                      for n in theorems(strip(read(root, lean)))]
        named = {lean_name(x) for r in results for x in [r.label, *r.items] if x} | \
            {unit_name(r.number, r) for r in results if not r.label}
        for name in stated:
            if not any(name == n or name.startswith(n + '_') for n in named):
                problems.append(f'{lean}: the theorem `{name}` is not named after a label of [{key}]')

        def is_stated(name):
            return name is not None and any(s == name or s.startswith(name + '_') for s in stated)
        unit_names = {unit_name(unit, r) for unit, r in units(results)}
        todo_path = f'Preprints/{key}.todo'
        todo = {}
        if os.path.exists(os.path.join(root, todo_path)):
            for k, line in enumerate(read(root, todo_path).split('\n'), 1):
                if not line.strip() or line.startswith('#'):
                    continue
                fields = line.split('\t')
                if len(fields) < 2 or not REASON.fullmatch(fields[1]):
                    problems.append(f'{todo_path}:{k}: not "label, tab, reason" with the reason '
                                    '`open`, `ready` or `after stage n`')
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
            done = is_stated(unit_name(unit, r)) or (r.label is not None and is_stated(lean_name(r.label)))
            listed = unit in todo or (r.label in todo and r.label != unit)
            if done and listed:
                problems.append(f'{todo_path}: {r.name()} (`{unit}`) is stated in {lean} and listed')
            elif not done and not listed:
                problems.append(f'[{key}] {r.name()} (`{unit}`): neither stated in {lean} nor '
                                f'listed in {todo_path}')
    return problems


def check(root):
    return check_imports(root) + check_defs(root) + check_comparator(root) + check_coverage(root)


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
    'FourierMukai/Sub/Defs.lean': 'import Mathlib.Tactic\n/-- d -/\ndef foo : Nat := 0\n',
    'Preprints/P.lean': 'import FourierMukai.Sub.Defs\nimport Mathlib.Tactic\nnamespace P\n'
                        '/-- t -/\ntheorem thm_a : True := by\n  sorry\n'
                        'theorem lem_b1_first : True := by\n  sorry\nend P\n',
    'FourierMukaiTest/Comparator/P.lean': 'import FourierMukai.Sub.Basic\nnamespace P\n'
                                          'theorem thm_a : True := trivial\n'
                                          'theorem lem_b1_first : True := trivial\nend P\n',
    'comparator/P.json': json.dumps({'challenge_module': 'Preprints.P',
                                     'solution_module': 'FourierMukaiTest.Comparator.P',
                                     'theorem_names': ['P.thm_a', 'P.lem_b1_first'],
                                     'permitted_axioms': AXIOMS}),
    'Preprints/P.todo': '# comment\nlem:b2\tafter stage 3\tnote\n1.4\topen\n',
}


def self_test():
    failures = 0

    def run(name, changes, want):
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

    lean, todo = SELF_FILES['Preprints/P.lean'], SELF_FILES['Preprints/P.todo']
    run('clean tree', {}, 0)
    run('import of the library', {'Preprints/P.lean': 'import FourierMukai.Sub.Basic\n' + lean}, 1)
    run('theorem in Defs.lean', {'FourierMukai/Sub/Defs.lean': 'theorem foo_eq : True := trivial\n'}, 1)
    run('comment in Defs.lean', {'FourierMukai/Sub/Defs.lean': '/-- theorem x -/\ndef y : Nat := 0\n'}, 0)
    run('theorem missing from the configuration',
        {'comparator/P.json': SELF_FILES['comparator/P.json'].replace(', "P.lem_b1_first"', '')}, 1)
    run('wrong axioms', {'comparator/P.json': SELF_FILES['comparator/P.json'].replace(
        ', "Quot.sound"', '')}, 1)
    run('no configuration', {'comparator/P.json': None}, 1)
    run('solution lacks a theorem', {'FourierMukaiTest/Comparator/P.lean':
                                     'namespace P\ntheorem thm_a : True := trivial\nend P\n'}, 1)
    run('result neither stated nor listed', {'Preprints/P.todo': todo.replace('1.4\topen\n', '')}, 1)
    run('result stated and listed', {'Preprints/P.todo': todo + 'thm:a\topen\n'}, 1)
    run('bad reason', {'Preprints/P.todo': todo.replace('after stage 3', 'later')}, 2)
    run('reason ready', {'Preprints/P.todo': todo.replace('after stage 3', 'ready')}, 0)
    run('unknown label', {'Preprints/P.todo': todo + 'lem:zz\topen\n'}, 1)
    run('theorem not named after a label',
        {'Preprints/P.lean': lean.replace('thm_a', 'thm_z'),
         'FourierMukaiTest/Comparator/P.lean':
             SELF_FILES['FourierMukaiTest/Comparator/P.lean'].replace('thm_a', 'thm_z'),
         'comparator/P.json': SELF_FILES['comparator/P.json'].replace('thm_a', 'thm_z')}, 2)
    named = {'Preprints/P.lean': lean.replace('end P', 'theorem remark_1_4_first : True := by\n  sorry\nend P'),
             'FourierMukaiTest/Comparator/P.lean': SELF_FILES['FourierMukaiTest/Comparator/P.lean']
             .replace('end P', 'theorem remark_1_4_first : True := trivial\nend P'),
             'comparator/P.json': SELF_FILES['comparator/P.json']
             .replace('"P.lem_b1_first"', '"P.lem_b1_first", "P.remark_1_4_first"'),
             'Preprints/P.todo': todo.replace('1.4\topen\n', '')}
    run('unlabelled result stated by kind and number', named, 0)
    run('part of a stated result listed', dict(named, **{'Preprints/P.todo': named['Preprints/P.todo']
                                                         + 'remark_1_4_second\tready\n'}), 0)
    run('stated part listed', dict(named, **{'Preprints/P.todo': named['Preprints/P.todo']
                                             + 'remark_1_4_first\tready\n'}), 1)
    run('part of no result listed', dict(named, **{'Preprints/P.todo': named['Preprints/P.todo']
                                                   + 'remark_1_5_first\tready\n'}), 1)
    run('whole result listed', {'Preprints/P.todo': '# c\nlem:b\topen\n1.4\topen\n'}, 1)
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
    problems = check(ROOT)
    for problem in problems:
        print(problem)
    print(f'check_preprints: {len(problems)} problem(s)')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
