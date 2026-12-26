# The trusted base of the manuscripts' results

A proof checked by Lean's kernel cannot certify what its statement means: that rests on the
definitions the statement uses, each of which is read against the mathematics (`AGENTS.md`,
"Architecture").  This audit lists them: the constants on whose meaning the statements of the
manuscripts' results depend, computed by [`TrustedBase.lean`](TrustedBase.lean), whose docstring gives
the method, on `main` at AxiomMath `f56a316` with the corrections of
`results/AXIOMMATH_EDITS.md`, in the library as `FourierMukaiSpaces` builds it.

## Result
| constants | all | with a row in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | with a row in `INTERIOR.md` | no row | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 490 | | | | |
| AxiomMath's, on the interface | 105 | 94 | 11 | 0 | 34 |
| AxiomMath's, in the interior | 488 | 75 | 413 | 0 | 64 |

* The roots are the 309 tagged declarations of `FourierMukai` and `FourierMukaiSpaces` and the 166
  statements of `Preprints/` in these two tiers.  The statements of `Preprints/` are what the
  comparator checks, and some are written with other definitions than the declaration that proves
  them.  The numbered results proved in `FourierMukaiFull` are covered by the audit of the whole
  library ("The whole library").
* Every AxiomMath constant of the trusted base is in `StacksFrontier`, written by AI and not
  reviewed by AxiomMath; none is in `StacksCore`.  So the review of all 593 of them is this
  project's: 544 definitions, 24 inductive types with their 24 constructors, and one opaque
  constant; no axiom.
* The interface, the 105 AxiomMath constants that the library's statements and definitions name,
  is where the review starts: 94 have a row and a verdict in the review list
  [`results/AXIOMMATH_MAP.md`](../../results/AXIOMMATH_MAP.md), and 11 are read in
  [`INTERIOR.md`](INTERIOR.md).  The interior is what they unfold to: 75 constants have rows in the
  review list, most of them in part B′, and 413 are read in `INTERIOR.md`.
* The library's 490 constants are its own definitions, 243 in the `Defs.lean` files and 247 in other
  modules; none is a proposition `…Input` or `…Statement`.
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

The same audit with `FourierMukaiFull` and `Preprints/Full/` imported too, run in the full AxiomMath
build, has as roots the 941 tagged declarations of the three tiers and the 480 statements of
`Preprints/`; its list is [`trusted-base-full.tsv`](trusted-base-full.tsv).

| constants | all | with a row in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | with a row in `INTERIOR.md` | no row | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 1 475 | | | | |
| AxiomMath's, on the interface | 638 | 591 | 47 | 0 | 149 |
| AxiomMath's, in the interior | 2 533 | 207 | 2 326 | 0 | 181 |

* Each of the 3 171 AxiomMath constants has a row.  None says something other than its source; where a
  definition omits a hypothesis of the source or restricts a universe, its row says so.
* All AxiomMath constants but one (`CategoryTheory.Filtration.ofAntitone`, in `StacksCore`) are in
  `StacksFrontier`: 2 925 definitions, 120 inductive types, 121 constructors, 5 opaque constants; no
  axiom.
* Of the library's 1 475 constants 504 are in the `Defs.lean` files and 971 in other modules; none is a
  proposition `…Input` or `…Statement`.  The statements of `Preprints/` alone need fewer: counted in the
  source text, by the names in them and in the definitions so found, at most 455 definitions, 379 in the
  `Defs.lean` files and 76 in modules these import.  The list is longer because it starts from the
  tagged declarations too, and contains instances, constructors and the constants inside proof terms.
* [`INTERIOR.md`](INTERIOR.md) reads 2 373 of them from their bodies, all *as
  stated*.  Among them are the three derived-tensor-product structures, each a derived functor
  with its comparison map and its compatibility with shifts, tied to the shift of the total
  complex by a field.  Such a datum is unique up to a unique isomorphism compatible with the
  comparison map, which carries the constraints built from it and commutes with the shifts.  The
  four rows of part B′ built from a datum are stated relative to it, and the library uses only
  the canonical datum.
* The citation of Stacks 079U in AxiomMath's files on K-flat bifunctors (`Homology/KFlat/`), for the
  compatibility of a bifunctor with the shifts of its two variables, is not what 079U states: 079U
  is the compatibility of $Lf^*$ with $\otimes^{\mathbf L}$.  The sign $(-1)^{pq}$ is that of 0FNG.
