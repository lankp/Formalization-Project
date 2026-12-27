#!/usr/bin/env python3
"""The AxiomMath modules the library uses.

    python3 scripts/axiommath/used.py [--check]

Writes `results/axiommath-used.tsv` (one line per AxiomMath module in the import closure of the
library: the module, its AxiomMath library, and the lowest tier of the library that imports it:
`spaces` or `full`).  The closure starts
from the three root files, from `FourierMukaiExamples.lean` and from the audit and
statement-check files of `FourierMukaiTest/`, which may import an AxiomMath module directly.  With `--check`, writes nothing and exits 1 if
the file is out of date.  In a checkout without AxiomMath's sources (CI's), the check is
skipped; `scripts/verify_all.sh` outside CI and the publish script run it on a full checkout.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
AX = os.path.join(ROOT, 'StacksProject')
IMP = re.compile(r'^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)', re.M)
AXLIBS = ('Stacks', 'StacksCore', 'StacksFrontier')
# The seeds of each tier: its root file, and the files of FourierMukaiTest that go with it.
TIERS = [
    ('spaces', ['FourierMukai', 'FourierMukaiSpaces', 'FourierMukaiTest.Audit',
                'FourierMukaiTest.AuditSpaces', 'FourierMukaiTest.StatementCheck',
                'FourierMukaiTest.StatementCheckSpaces']),
    ('full', ['FourierMukaiFull', 'FourierMukaiTest.AuditFull',
              'FourierMukaiTest.AuditFullCoherent',
              'FourierMukaiTest.AuditFullCompleteIntersection',
              'FourierMukaiTest.AuditFullCounterexamples',
              'FourierMukaiTest.AuditFullDerivedEquivalence',
              'FourierMukaiTest.AuditFullDirectImage', 'FourierMukaiTest.AuditFullDivisors',
              'FourierMukaiTest.AuditFullDuality',
              'FourierMukaiTest.AuditFullExamples', 'FourierMukaiTest.AuditFullInvariants',
              'FourierMukaiTest.AuditFullLocalAlgebra', 'FourierMukaiTest.AuditFullSingularity',
              'FourierMukaiTest.StatementCheckFull',
              'FourierMukaiExamples', 'FourierMukaiTest.AuditExamples']),
]


def path(module):
    base = AX if module.split('.')[0] in AXLIBS else ROOT
    return os.path.join(base, module.replace('.', '/') + '.lean')


def closure(seeds):
    seen, stack = set(), list(seeds)
    while stack:
        m = stack.pop()
        if m in seen or not os.path.exists(path(m)):
            continue
        seen.add(m)
        stack += [x for x in IMP.findall(open(path(m), encoding='utf8').read())
                  if x.split('.')[0] in AXLIBS + ('FourierMukai', 'FourierMukaiSpaces',
                                                 'FourierMukaiFull', 'FourierMukaiTest',
                                                 'FourierMukaiExamples')]
    return {m for m in seen if m.split('.')[0] in AXLIBS}


def main():
    if not os.path.isdir(os.path.join(AX, 'StacksFrontier')):
        # CI checks the repository out without AxiomMath's sources
        print("skipped: AxiomMath's sources are not in this checkout")
        sys.exit(0 if '--check' in sys.argv else 1)
    tier, seeds = {}, []
    for name, s in TIERS:
        seeds += s
        for m in closure(seeds):
            tier.setdefault(m, name)
    rows = sorted((m, m.split('.')[0], t) for m, t in tier.items())
    tsv = 'module\tlibrary\ttier\n' + ''.join('\t'.join(r) + '\n' for r in rows)
    out = {'results/axiommath-used.tsv': tsv}
    stale = [p for p, text in out.items()
             if not os.path.exists(os.path.join(ROOT, p))
             or open(os.path.join(ROOT, p), encoding='utf8').read() != text]
    if '--check' in sys.argv:
        for p in stale:
            print(f'{p}: out of date (run scripts/axiommath/used.py)')
        sys.exit(1 if stale else 0)
    for p, text in out.items():
        open(os.path.join(ROOT, p), 'w', encoding='utf8').write(text)
    print(f'{len(rows)} AxiomMath modules used')


if __name__ == '__main__':
    main()
