# The trusted base

Lean's kernel checks proofs.  It does not check what a statement means: that rests on the definitions the
statement uses.  This page counts them and says where each was read against the mathematics.

The counts and lists do not cover [Lan26m] yet.  Of AxiomMath's definitions that only its statements use, some are
still to be read.

## The whole library

The roots are the 941 labelled theorems of the three tiers and the 480 statements of `Preprints/`.  They depend
on these constants:

| Constants | all | read in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | read in `INTERIOR.md` | unread | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 1 475 | | | | |
| AxiomMath's, named by the library | 638 | 591 | 47 | 0 | 149 |
| AxiomMath's, behind those | 2 533 | 207 | 2 326 | 0 | 181 |

- **AxiomMath's.**  All 3 171 are read, in [`AXIOMMATH_MAP.md`](../../results/AXIOMMATH_MAP.md),
  [`AXIOMMATH_TAGS.md`](../../results/AXIOMMATH_TAGS.md) or [`INTERIOR.md`](INTERIOR.md).  None says something
  other than its source; where one omits a hypothesis or restricts a universe, its row says so.  All but one
  (`CategoryTheory.Filtration.ofAntitone`) are in `StacksFrontier`, which is written by AI and which AxiomMath has
  not reviewed.  None is
  an axiom; 5 are opaque.
- **The library's.**  504 are in the `Defs.lean` files, 971 in other modules.  The statements of `Preprints/`
  alone need at most 455 definitions, 379 of them in `Defs.lean` files.
- **The derived tensor product.**  Three structures in `INTERIOR.md` hold a derived functor with its comparison
  map and shifts.  Such a datum is unique up to a unique compatible isomorphism, and the library uses only the
  canonical one.
- **A citation.**  AxiomMath's files in `Homology/KFlat/` cite Stacks 079U for the shifts of a bifunctor; 079U
  is the compatibility of $Lf^*$ with $\otimes^{\mathbf L}$.  The sign $(-1)^{pq}$ is that of 0FNG.

## The first two tiers

The roots are 309 labelled theorems and 166 statements of `Preprints/`.

| Constants | all | read in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | read in `INTERIOR.md` | unread | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 490 | | | | |
| AxiomMath's, named by the library | 105 | 94 | 11 | 0 | 34 |
| AxiomMath's, behind those | 488 | 75 | 413 | 0 | 64 |

## Lists and method

- [`trusted-base-full.tsv`](trusted-base-full.tsv) lists the constants of the whole library,
  [`trusted-base.tsv`](trusted-base.tsv) those of the first two tiers: module, kind, place, name, Stacks tags and
  review.
- [`TrustedBase.lean`](TrustedBase.lean) computes them, at AxiomMath `f56a316` with the corrections of
  `results/AXIOMMATH_EDITS.md`; its docstring gives the method.
- The lists may hold a constant on which no meaning depends, since proofs inside definitions are followed too.
  They miss none of the library's or AxiomMath's.
- A constant counts as read only if a table row names it.
