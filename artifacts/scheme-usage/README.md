# How much of `FourierMukai/Scheme/` the rest of the library uses

`FourierMukai/Scheme/` is the older layer of the library (68 modules, 13 206 lines: 43 on Mathlib
alone, 25 in the second tier), which wave A removes after moving or rewiring what the rest of
the library uses.  This audit measures that use at the level of declarations, and proposes a
target for each module.

## Result

| | |
|---|---|
| constants defined in `FourierMukai.Scheme.*` | 1 626 |
| of which used by the rest of the library | 1 234 |
| declarations written in the source | 634 |
| of which not reached from the rest of the library | 27 |
| modules | 68 |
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
declarations, and the declarations not reached.  Fourteen modules are imported outside
`FourierMukai/Scheme/`, by eleven modules; the others are reached through them.

## Targets

[`targets.tsv`](targets.tsv) has one row per module: its lines, the counts of `scheme-use.tsv`,
the modules outside `FourierMukai/Scheme/` that import it, and a proposed target of one of
three kinds:

* `path`: the file of the subject folders of `AGENTS.md` ("Architecture") where the module goes
  (30 modules; the modules that used none of the library's notions are in
  `FourierMukai/ForMathlib/` already);
* `replace`: the Mathlib or AxiomMath declarations that make its used constants unnecessary,
  marked "partial" where a bridge or a residue remains (34 modules);
* `split`: the parts and their targets (4 modules).

In `FourierMukai/WeakApproximability/`, the modules of the ring case (`D(A-Mod)`, its standard
aisle, Koszul approximation, `D_{V(I)}(A)`) go to the subfolder `Affine/`, under names without
the prefix `Affine`, and the statements about triangulated categories stay at the top level; the
reason column of these rows begins with "ring case" or "triangulated".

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
