# The trusted base of the paper results

A proof checked by Lean's kernel cannot certify what its statement means: that rests on the
definitions the statement uses, each of which is read against the mathematics (`AGENTS.md`, "What
is checked by whom").  This audit lists them: the constants on whose meaning the statements of the
paper results depend, computed by [`TrustedBase.lean`](TrustedBase.lean), whose docstring gives
the method, on `main` at AxiomMath `f56a316` with the corrections of
`results/AXIOMMATH_EDITS.md`, in the library as `FourierMukaiSpaces` builds it.

## Result

| constants | all | named in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | with a Stacks tag |
|---|---|---|---|
| the library's | 528 | | |
| AxiomMath's, on the interface | 166 | 166 | 50 |
| AxiomMath's, in the interior | 917 | 89 | 76 |

* The roots are the 225 tagged declarations of `FourierMukai` and `FourierMukaiSpaces`.  The 85
  numbered results proved in `FourierMukaiFull` are not among them: that library needs the full
  AxiomMath build, where the verifier reruns the audit with `import FourierMukaiFull`.
* Every AxiomMath constant of the trusted base is in `StacksFrontier`, written by AI and not
  reviewed by AxiomMath; none is in `StacksCore`.  So the review of all 1 083 of them is this
  project's: 1 018 definitions, 31 inductive types with their 31 constructors, and 3 opaque
  constants; no axiom.
* The interface, the 166 AxiomMath constants that the library's statements and definitions name,
  is where the review starts; each has a row and a verdict in the review list
  [`results/AXIOMMATH_MAP.md`](../../results/AXIOMMATH_MAP.md), parts A and B.  The interior is
  what they unfold to; the 89 interior constants the review list names are those the rows of the
  interface mention.
* The library's 528 constants include 89 propositions `…Input` and `…Statement`, the premises
  that wave A removes; the rest are the library's own definitions, which the `Defs.lean` files of
  wave A gather for the comparator.
* The walk follows the values of definitions whole, proof terms inside them included, so it may
  list a constant on which no statement's meaning depends; it misses none of the library's or
  AxiomMath's.

The list, one constant per line (module, kind, place, name, Stacks tags, whether the review list
names it), is [`trusted-base.tsv`](trusted-base.tsv).
