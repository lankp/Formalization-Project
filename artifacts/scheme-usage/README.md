# How much of `FourierMukai/Scheme/` the rest of the library uses

`FourierMukai/Scheme/` is the older layer of the library (79 modules, 20 942 lines, on Mathlib
alone), which wave A removes after moving or rewiring what the rest of the library uses.  This
audit measures that use at the level of declarations, and proposes a target for each module.

## Result

| | |
|---|---|
| constants defined in `FourierMukai.Scheme.*` | 2 778 |
| of which used by the rest of the library | 1 470 |
| declarations written in the source | 1 278 |
| of which not reached from the rest of the library | 522 |
| modules | 79 |
| modules with no used constant | 0 |

A constant counts as used when it lies in the dependency closure
(`ConstantInfo.getUsedConstantsAsSet`, through statements and proofs) of a seed.  The seeds are
every constant of `FourierMukai`, `FourierMukaiSpaces` and `FourierMukaiFull` outside
`FourierMukai.Scheme`, and every name pinned in `FourierMukaiTest/StatementCheck.lean`,
`FourierMukaiTest/StatementCheckSpaces.lean` and `FourierMukaiTest/StatementCheckFull.lean`.  A
declaration written in the source is a constant other than an internal name, an auxiliary
recursor, a constructor, a projection or an equation lemma.  A declaration not reached is dead:
deleting it changes nothing the rest of the library states or proves (an instance or simp lemma
that elaboration inserted is in the closure already), which the three builds confirm.

[`scheme-use.tsv`](scheme-use.tsv) gives per module: the used constants, the constants, the
declarations, and the declarations not reached.  Ten modules are imported outside
`FourierMukai/Scheme/`, by ten modules; the others are reached through them.

## Targets

[`targets.tsv`](targets.tsv) has one row per module: its lines, the counts of `scheme-use.tsv`,
the modules outside `FourierMukai/Scheme/` that import it, and a proposed target of one of
three kinds:

* `path`: the file of the subject folders of `AGENTS.md` ("Architecture") where the module goes,
  `FourierMukai/ForMathlib/…` when it uses none of the library's notions (35 modules);
* `replace`: the Mathlib or AxiomMath declarations that make its used constants unnecessary,
  marked "partial" where a bridge or a residue remains (39 modules);
* `split`: the parts and their targets (5 modules).

Every declaration a row names exists in Mathlib, AxiomMath or the library at the pinned
revisions.  The targets are proposals: they are fixed with the maintainer before any module
moves.

## How to reproduce

From the repository root, with `FourierMukai`, `FourierMukaiSpaces` and `FourierMukaiFull` built:

```bash
lake env lean --run artifacts/scheme-usage/SchemeUse.lean FourierMukaiTest/StatementCheck.lean \
  FourierMukaiTest/StatementCheckSpaces.lean FourierMukaiTest/StatementCheckFull.lean \
  > scheme-use.txt
python3 -I artifacts/scheme-usage/deletable.py . scheme-use.txt
```

`SchemeUse.lean` prints the per-module counts (about five minutes); `deletable.py` finds the
modules with no used constant whose importers are all deletable too.
