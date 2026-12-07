# How much of `FourierMukai/Scheme/` the rest of the library uses

`FourierMukai/Scheme/` is the older layer of the library (98 modules, 27 036 lines), which wave A
removes after moving or rewiring what the rest of the library uses.  This audit measures that use
at the level of declarations, on `main` at AxiomMath `f56a316`.

## Result

| | |
|---|---|
| constants defined in `FourierMukai.Scheme.*` | 3 836 |
| of which used by the rest of the library | 1 470 |
| modules | 98 |
| modules with no used constant | 19 (5 440 lines) |
| modules deletable as the imports stand | 0 |

A constant counts as used when it lies in the dependency closure
(`ConstantInfo.getUsedConstantsAsSet`, through statements and proofs) of a seed.  The seeds are
every constant of `FourierMukai` and `FourierMukaiSpaces` outside `FourierMukai.Scheme`, and
every name pinned in `FourierMukaiTest/StatementCheck.lean`,
`FourierMukaiTest/StatementCheckSpaces.lean` and `FourierMukaiTest/StatementCheckFull.lean`.  The per-module counts (module, used, defined) are in
[`scheme-use.tsv`](scheme-use.tsv).

The 19 modules with no used constant are:

```
AffineSupportedCoprodLift  CompactBoundedAbove  CompactToPerfect  CompactToPerfectBoundedFree
M4CompactM  M4FiniteFreeBody  M4Improvement  M4ProjectionFiniteFree  M4StageFiniteFree
M4TransitionFiniteFree  M4Unconditional  PerfectField  PerfectModelConverse  PerfectRingStacks
SchemeFiniteCoverInduction  SchemeSupportedExcision  SchemeSupportedFiniteCoverInduction
SchemeSupportedTwoOpen  WeakApprox
```

None can be deleted as the imports stand: each is imported, directly or through others of the
19, by one of eight modules whose constants are used.

| used module | imports (of the 19) |
|---|---|
| `AffineKoszulGenerator` | `AffineSupportedCoprodLift` |
| `Neeman32Inputs` | `M4Unconditional`, `PerfectField` |
| `PerfectCompactThick` | `PerfectRingStacks` |
| `SchemeNeemanFiniteCoverAssembly` | `SchemeSupportedFiniteCoverInduction` |
| `OpenClosedCompletion` | `SchemeSupportedExcision` |
| `OpenClosedGlue` | `SchemeSupportedTwoOpen` |
| `Affine`, `PaperTwoOpenGluing` | `WeakApprox` |

## For wave A

Removing those eight import lines (and the 19 lines of the root file `FourierMukai.lean`) should
free all 19 modules, since none of their constants is used.  An import can still supply
something that is not a constant (a simp set, notation, a scoped instance), so each removal is
confirmed by a build.  The remaining 79 modules hold the 1 470 used constants: they are moved
into the target tree by subject or replaced by Mathlib or AxiomMath declarations.

## How to reproduce

From the repository root, with `FourierMukai` and `FourierMukaiSpaces` built:

```bash
lake env lean --run artifacts/scheme-usage/SchemeUse.lean FourierMukaiTest/StatementCheck.lean \
  FourierMukaiTest/StatementCheckSpaces.lean FourierMukaiTest/StatementCheckFull.lean \
  > scheme-use.txt
python3 -I artifacts/scheme-usage/deletable.py . scheme-use.txt
```

`SchemeUse.lean` prints the per-module counts (about a minute); `deletable.py` finds the modules
with no used constant whose importers are all deletable too.
