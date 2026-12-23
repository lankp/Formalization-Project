# How much of `FourierMukai/Scheme/` the rest of the library uses

`FourierMukai/Scheme/` is the older layer of the library (7 modules, 876 lines: 5 on Mathlib
alone, 2 in the second tier), which wave A removes after moving or rewiring what the rest of
the library uses.  This audit measures that use at the level of declarations, and proposes a
target for each module.

## Result

| | |
|---|---|
| constants defined in `FourierMukai.Scheme.*` | 102 |
| of which used by the rest of the library | 88 |
| declarations written in the source | 58 |
| of which not reached from the rest of the library | 3 |
| modules | 7 |
| modules with no used constant | 0 |

A constant counts as used when it lies in the dependency closure
(`ConstantInfo.getUsedConstantsAsSet`, through statements and proofs) of a seed.  The seeds are
every constant of `FourierMukai`, `FourierMukaiSpaces` and `FourierMukaiFull` outside
`FourierMukai.Scheme`, and every name pinned in `FourierMukaiTest/StatementCheck.lean`,
`FourierMukaiTest/StatementCheckSpaces.lean` and `FourierMukaiTest/StatementCheckFull.lean` or
audited in `FourierMukaiTest/Audit.lean`, `FourierMukaiTest/AuditSpaces.lean` and
`FourierMukaiTest/AuditFull.lean`.  A declaration
written in the source is a constant other than an internal name, an auxiliary recursor, a
constructor, a projection, an equation lemma or a `congr_simp` lemma.

Every declaration not reached is kept for a reason outside the code: it is named in
`results/COVERAGE.md`, `results/LITERATURE.md` or `results/OPEN_INPUTS.md` (the open named
hypotheses of the older layer and their consumers), or needed by one that is, or it is a
`…_assoc` lemma that `@[reassoc]` generates from a declaration that is reached.  Any other
unreached declaration would be dead: deleting it changes nothing the rest of the library states
or proves (an instance or simp lemma that elaboration inserted is in the closure already).

[`scheme-use.tsv`](scheme-use.tsv) gives per module: the used constants, the constants, the
declarations, and the declarations not reached.  Six modules are imported outside
`FourierMukai/Scheme/`, by six modules; `AffineMain` is reached through `PerfectCompactThick`.

## Targets

[`targets.tsv`](targets.tsv) has one row per module: its lines, the counts of `scheme-use.tsv`,
the modules outside `FourierMukai/Scheme/` that import it, and the target.  All 7 rows are of the
kind `replace`: they name the Mathlib or AxiomMath declarations that make the used constants
unnecessary, marked "partial" where a bridge or a residue remains (4 modules).

Every declaration a row names exists in Mathlib, AxiomMath or the library at the pinned
revisions.

## How to reproduce

From the repository root, with `FourierMukai`, `FourierMukaiSpaces` and `FourierMukaiFull` built:

```bash
lake env lean --run artifacts/scheme-usage/SchemeUse.lean FourierMukaiTest/StatementCheck.lean \
  FourierMukaiTest/StatementCheckSpaces.lean FourierMukaiTest/StatementCheckFull.lean \
  FourierMukaiTest/Audit.lean FourierMukaiTest/AuditSpaces.lean FourierMukaiTest/AuditFull.lean \
  > scheme-use.txt
python3 -I artifacts/scheme-usage/deletable.py . scheme-use.txt
```

`SchemeUse.lean` prints the per-module counts (about five minutes); `deletable.py` finds the
modules with no used constant whose importers are all deletable too.
