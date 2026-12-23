#!/usr/bin/env python3
"""Generate results/PROGRESS.md: a public, reproducible progress summary.

Everything is computed from files in the repository, so anyone can regenerate and
check it:
  * results/COVERAGE.md          per-result status of the formalized manuscripts (status codes P C H T D N —)
  * results/statement-baseline.txt   the pinned headline declarations and their axioms
  * the Lean sources              module and line counts, `sorry` occurrences

Usage:  python3 scripts/progress.py            (writes results/PROGRESS.md)
        python3 scripts/progress.py --check    (exit 1 if the file is out of date)
"""
import os, re, sys, subprocess, datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def rd(p): return open(os.path.join(ROOT, p), encoding='utf8').read()

CODES = ['P', 'C', 'H', 'T', 'D', 'N', '—']
NAMES = {'P': 'proved', 'C': 'proved, conditional on named inputs', 'H': 'interface field / hypothesis only',
         'T': 'stated as a target, not proved', 'D': 'definition or setup rendered',
         'N': 'a remark with nothing to state', '—': 'absent'}
ROW = re.compile(r'^\| *((?:Thm|Theorem|Lem|Lemma|Prop|Proposition|Cor|Corollary|Def|Definition|Setup|Rem|Remark|Rmk|Ex|Example|Question|Lem-Def|Lemma-Def)[^|]*)\|([^|]*)\|([^|]*)\|')

def coverage():
    s = rd('results/COVERAGE.md')
    # One section per manuscript: `## <KEY>, *title*`, up to the next `## ` heading.
    heads = [(m.group(1), m.start()) for m in re.finditer(r'^## ([A-Za-z0-9]+), \*', s, re.M)]
    ends = [m.start() for m in re.finditer(r'^## ', s, re.M)] + [len(s)]
    parts = [(k, s[i:min(e for e in ends if e > i)]) for k, i in heads]
    out = {}
    for name, part in parts:
        counts = {c: 0 for c in CODES}
        for line in part.split('\n'):
            m = ROW.match(line)
            if not m: continue
            code = m.group(3).strip().split(' ')[0].replace('–', '—') or '—'
            if code.startswith('Q') or m.group(1).strip().startswith('Question'): continue
            counts[code if code in counts else '—'] += 1
        out[name] = counts
    return out

def pinned():
    s = rd('results/statement-baseline.txt')
    if os.path.exists(os.path.join(ROOT, 'results/statement-baseline-spaces.txt')):
        s += '\n' + rd('results/statement-baseline-spaces.txt')
    decls = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", s, re.M)
    return [(d, ', '.join(a.strip() for a in ax.split(',') if a.strip())) for d, ax in decls]

def lean_stats():
    files = []
    for d in ('FourierMukai',):
        for dp, _, fs in os.walk(os.path.join(ROOT, d)):
            files += [os.path.join(dp, f) for f in fs if f.endswith('.lean')]
    lines = sum(sum(1 for _ in open(f, encoding='utf8')) for f in files)
    sorry_files = [os.path.relpath(f, ROOT) for f in files
                   if re.search(r'^\s*sorry\b|:= sorry|by sorry|\bsorry$', open(f, encoding='utf8').read(), re.M)]
    return len(files), lines, sorry_files

def distance():
    """What separates the code from AGENTS.md, counted from the sources and the baselines."""
    files = []
    for dp, _, fs in os.walk(os.path.join(ROOT, 'FourierMukai')):
        files += [os.path.join(dp, f) for f in fs if f.endswith('.lean')]
    text = {os.path.relpath(f, ROOT): open(f, encoding='utf8').read() for f in files}
    def count(rx, flags=re.M): return sum(len(re.findall(rx, t, flags)) for t in text.values())
    scheme = {f: t for f, t in text.items() if f.startswith('FourierMukai/Scheme/')}
    importers = sum(1 for f, t in text.items()
                    if f not in scheme and re.search(r'^import FourierMukai\.Scheme\.', t, re.M))
    decl = r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
    rows = [
        ('files of the older layer `FourierMukai/Scheme/`', len(scheme)),
        ('lines of the older layer', sum(t.count('\n') for t in scheme.values())),
        ('files outside it that import it', importers),
        ('modules `…Inputs.lean` and `…Discharge.lean`',
         sum(1 for f in text if re.search(r'(Inputs?|Discharge)\.lean$', f))),
        ('definitions `…Input`, `…Inputs` and `…Statement`',
         count(decl + r'(?:def|abbrev|structure|class)\s+\S*(?:Inputs?|Statement)\b')),
        ('declarations `…_unconditional`',
         count(decl + r'(?:theorem|lemma|def|abbrev|instance)\s+\S*_unconditional\b')),
        ('`erw`', count(r'\berw\b')),
        ('`abbrev`', count(decl + r'abbrev\s')),
    ]
    kinds = {}
    for line in rd('scripts/gates-baseline.txt').splitlines():
        if line.startswith('#') or not line.strip(): continue
        kind, _, n = line.split('\t')
        k = kinds.setdefault(kind, [0, 0]); k[0] += 1; k[1] += int(n)
    for kind in sorted(kinds):
        rows.append((f'`scripts/gates-baseline.txt`: `{kind}` (files, findings)',
                     f'{kinds[kind][0]}, {kinds[kind][1]}'))
    import json
    rows.append(('`scripts/nolints.json`: findings of `runLinter`', len(json.loads(rd('scripts/nolints.json')))))
    rows.append(('`scripts/nolints-style.txt`: exceptions of `lint-style`',
                 sum(1 for l in rd('scripts/nolints-style.txt').splitlines() if l.strip() and not l.startswith('#'))))
    return rows

def render():
    cov = coverage(); dec = pinned(); nfiles, nlines, sorry_files = lean_stats()
    std = {'propext', 'Classical.choice', 'Quot.sound'}
    clean = sum(1 for _, ax in dec if set(a.strip() for a in ax.split(',') if a.strip()) <= std)
    L = ['# Progress', '',
         'Generated by `scripts/progress.py` from the repository itself '
         '(`results/COVERAGE.md`, `results/statement-baseline.txt`, the Lean sources); '
         'regenerate with `python3 scripts/progress.py`.  Do not edit by hand.', '',
         '## Numbered results of the formalized manuscripts', '',
         'Status codes as defined in [`COVERAGE.md`](COVERAGE.md).  **P** counts a result proved with '
         'nothing assumed beyond Mathlib and AxiomMath; `COVERAGE.md` names the declaration per row, and '
         'each difference from the manuscripts is stated in the docstring of the result.', '',
         '| manuscript | ' + ' | '.join(CODES) + ' | total |', '|---|' + '---:|' * (len(CODES) + 1)]
    for p in cov:
        c = cov[p]; L.append(f'| {p} | ' + ' | '.join(str(c[k]) for k in CODES) + f' | {sum(c.values())} |')
    L += ['', '| code | meaning |', '|---|---|'] + [f'| {k} | {NAMES[k]} |' for k in CODES]
    L += ['', '## Pinned headline declarations', '',
          f'{len(dec)} declarations are pinned in [`statement-baseline.txt`](statement-baseline.txt) and '
          f'[`statement-baseline-spaces.txt`](statement-baseline-spaces.txt) (`FourierMukaiSpaces`) and re-checked '
          f'by `scripts/check_statements.sh` (`--spaces` for the second); {clean} of them depend only on `propext`, `Classical.choice`, '
          '`Quot.sound` (no `sorryAx`, no other axiom).', '',
          '| declaration | axioms |', '|---|---|']
    L += [f'| `{d}` | {ax.strip() or "none"} |' for d, ax in dec]
    L += ['', '## Distance to the standard', '',
          'What separates the code from `AGENTS.md`, counted from the Lean sources of `FourierMukai/` '
          'and from the baselines of the checks.  The counts only fall; documents cite this table '
          'instead of repeating a count.', '', '| measure | count |', '|---|---:|']
    L += [f'| {name} | {n} |' for name, n in distance()]
    run = os.path.exists(os.path.join(ROOT, 'results', 'VERIFICATION_RUN.md'))
    L += ['', '## Verification', '',
          'The end-to-end verification of the whole tree is reported in '
          '[`VERIFICATION_RUN.md`](VERIFICATION_RUN.md).' if run else
          'No end-to-end verification of the whole tree (`scripts/verify_all.sh --full`, which '
          'writes `VERIFICATION_RUN.md`) is recorded yet.', '',
          '## Size and `sorry`s', '',
          f'{nfiles} Lean modules, {nlines:,} lines in `FourierMukai/`.  '
          f'Files containing `sorry`: {", ".join("`"+f+"`" for f in sorry_files) or "none"} '
          '(the project keeps none).', '']
    return '\n'.join(L)

if __name__ == '__main__':
    out = os.path.join(ROOT, 'results', 'PROGRESS.md'); txt = render()
    if '--check' in sys.argv:
        cur = open(out, encoding='utf8').read() if os.path.exists(out) else ''
        sys.exit(0 if cur == txt else 1)
    open(out, 'w', encoding='utf8').write(txt); print(f'wrote {os.path.relpath(out, ROOT)}')
