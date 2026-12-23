# The trusted base of the manuscripts' results

A proof checked by Lean's kernel cannot certify what its statement means: that rests on the
definitions the statement uses, each of which is read against the mathematics (`AGENTS.md`, "What
is checked by whom").  This audit lists them: the constants on whose meaning the statements of the
manuscripts' results depend, computed by [`TrustedBase.lean`](TrustedBase.lean), whose docstring gives
the method, on `main` at AxiomMath `f56a316` with the corrections of
`results/AXIOMMATH_EDITS.md`, in the library as `FourierMukaiSpaces` builds it.

## Result
| constants | all | with a row in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | with a row in `INTERIOR.md` | no row | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 269 | | | | |
| AxiomMath's, on the interface | 41 | 39 | | 2 | 17 |
| AxiomMath's, in the interior | 77 | 32 | 44 | 1 | 24 |

* The roots are the 220 tagged declarations of `FourierMukai` and `FourierMukaiSpaces`.  The
  numbered results proved in `FourierMukaiFull` are covered by the audit of the whole library
  ("The whole library").
* Every AxiomMath constant of the trusted base is in `StacksFrontier`, written by AI and not
  reviewed by AxiomMath; none is in `StacksCore`.  So the review of all 118 of them is this
  project's: 104 definitions and 7 inductive types with their 7 constructors; no opaque constant
  and no axiom.
* The interface, the 41 AxiomMath constants that the library's statements and definitions name,
  is where the review starts; 39 have a row and a verdict in the review list
  [`results/AXIOMMATH_MAP.md`](../../results/AXIOMMATH_MAP.md), parts A and B.  The interior is
  what they unfold to: 32 constants have rows in part B′, and 44 are read in
  [`INTERIOR.md`](INTERIOR.md).
* Three constants have no row yet: `AlgebraicGeometry.IsRegular` and
  `AlgebraicGeometry.Space.IsRegularAt` on the interface, and
  `AlgebraicGeometry.Space.HasQuasiCompactMonomorphicFieldRepresentative` in the interior.
* The library's 269 constants are its own definitions, which the `Defs.lean` files of wave A
  gather for the comparator; none is a proposition `…Input` or `…Statement`.
* The walk follows the values of definitions whole, proof terms inside them included, so it may
  list a constant on which no statement's meaning depends; it misses none of the library's or
  AxiomMath's.

The list, one constant per line (module, kind, place, name, Stacks tags, and the review: `listed`,
`read` or `-`), is [`trusted-base.tsv`](trusted-base.tsv).  A constant counts as having a row only
when a table row names it in its AxiomMath column (in `INTERIOR.md`, its column `constant`),
resolved to its full name by the conventions of `AXIOMMATH_MAP.md`; a mention in a description,
a path or another row's prose does not count.  The docstring of `TrustedBase.lean` gives the
rules.

## The whole library

The same audit with `import FourierMukaiFull` added, run in the full AxiomMath build, has the 508
tagged declarations of the three roots as roots; its list is
[`trusted-base-full.tsv`](trusted-base-full.tsv).

| constants | all | with a row in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | with a row in `INTERIOR.md` | no row | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 582 | | | | |
| AxiomMath's, on the interface | 167 | 154 | 2 | 11 | 49 |
| AxiomMath's, in the interior | 1 126 | 118 | 945 | 63 | 108 |

* All 1 293 AxiomMath constants are in `StacksFrontier`, none in `StacksCore`: 1 196 definitions,
  47 inductive types with their 47 constructors, 3 opaque constants; no axiom.
* None of the library's 582 constants is a proposition `…Input` or `…Statement`.
* [`INTERIOR.md`](INTERIOR.md) reads 947 constants from their bodies, in 918 rows, all *as
  stated*.  Among them are the three derived-tensor-product structures, each a derived functor
  with its comparison map and its compatibility with shifts, tied to the shift of the total
  complex by a field.  Such a datum is unique up to a unique isomorphism compatible with the
  comparison map, which carries the constraints built from it and commutes with the shifts.  The
  four rows of part B′ built from a datum are stated relative to it, and the library uses only
  the canonical datum.
* 74 AxiomMath constants have no row yet (marked `-` in `trusted-base-full.tsv`), 11 on the
  interface and 63 in the interior: the three named above, the supported and quasi-coherent derived
  categories of `Stacks.Duality`, the derived category of the small étale site and its trace maps,
  the K-flat derived bifunctors (`CochainComplex.KFlatBifunctor`, `CochainComplex.DerivedTensor`),
  perfect and strictly perfect complexes, and `moduleSheavesAbelian`. The statements that reach
  them lost their premises in wave A, which exposes these definitions; their review is
  open.
