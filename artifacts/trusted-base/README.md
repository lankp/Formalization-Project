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
| the library's | 528 | | | | |
| AxiomMath's, on the interface | 166 | 166 | | 0 | 50 |
| AxiomMath's, in the interior | 919 | 83 | 836 | 0 | 78 |

* The roots are the 225 tagged declarations of `FourierMukai` and `FourierMukaiSpaces`.  The
  numbered results proved in `FourierMukaiFull` are covered by the audit of the whole library
  ("The whole library").
* Every AxiomMath constant of the trusted base is in `StacksFrontier`, written by AI and not
  reviewed by AxiomMath; none is in `StacksCore`.  So the review of all 1 085 of them is this
  project's: 1 018 definitions, 32 inductive types with their 32 constructors, and 3 opaque
  constants; no axiom.
* The interface, the 166 AxiomMath constants that the library's statements and definitions name,
  is where the review starts; each has a row and a verdict in the review list
  [`results/AXIOMMATH_MAP.md`](../../results/AXIOMMATH_MAP.md), parts A and B.  The interior is
  what they unfold to: its 78 tagged constants and 5 others have rows in part B′, and the other
  836 are read in [`INTERIOR.md`](INTERIOR.md).
* The library's 528 constants include 89 propositions `…Input` and `…Statement`, the premises
  that wave A removes; the rest are the library's own definitions, which the `Defs.lean` files of
  wave A gather for the comparator.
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

The same audit with `import FourierMukaiFull` added, run in the full AxiomMath build, has the 406
tagged declarations of the three roots as roots; its list is
[`trusted-base-full.tsv`](trusted-base-full.tsv).

| constants | all | with a row in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | with a row in `INTERIOR.md` | no row | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 687 | | | | |
| AxiomMath's, on the interface | 201 | 201 | | 0 | 62 |
| AxiomMath's, in the interior | 1 075 | 101 | 974 | 0 | 98 |

* All 1 276 AxiomMath constants are in `StacksFrontier`, none in `StacksCore`: 1 179 definitions
  (the library's included), 47 inductive types with their 47 constructors, 3 opaque constants; no
  axiom.
* The library's 687 constants include 119 propositions `…Input` and `…Statement`.
* Every constant of the interface has a row of its own in the review list (parts A and B), and so
  has every tagged constant of the interior (part B′), with 3 untagged ones.
* [`INTERIOR.md`](INTERIOR.md) reads the other 974 constants of the interior, all untagged, from
  their bodies, in 918 rows, all *as stated*.  Among them are the three
  derived-tensor-product structures, each a derived functor with its comparison map and its
  compatibility with shifts, tied to the shift of the total complex by a field.  Such a
  datum is unique up to a unique isomorphism compatible with the comparison map, which carries
  the constraints built from it and commutes with the shifts.  The four rows of part B′ built
  from a datum are stated relative to it, and the library uses only the canonical datum.
* Every AxiomMath constant of the trusted base thus has a row of its own: none is marked `-` in
  either list.
