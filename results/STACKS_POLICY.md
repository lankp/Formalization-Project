# Building on AxiomMath/Stacks

The library uses AxiomMath/Stacks (<https://github.com/AxiomMath/Stacks>, Apache-2.0), the Lean formalization
of the Stacks Project, as an extension of Mathlib.  Its theorems are used by name.

## In the repository

- The code is [`StacksProject/`](../StacksProject/), at upstream's commit
  `f56a316ddf7a930906d88b78d6f9a2668cffd0cf` (Lean and Mathlib `v4.35.0`), with its history, licence and authors.
- [`AXIOMMATH_EDITS.md`](AXIOMMATH_EDITS.md) lists every change made here.
- [`AXIOMMATH_USED.md`](AXIOMMATH_USED.md) lists the modules the library uses.
- `FourierMukaiSpaces` uses about 6 700 modules, those of `scripts/axiommath/spaces-imports.txt`;
  `FourierMukaiFull` uses about 18 000 more.

After version 2 the library takes in only what it needs, and the copy in `StacksProject/` goes.  A new
manuscript that needs more takes it from AxiomMath, with origin and commit named.  The credit in
[`README.md`](../README.md), AxiomMath's licence and its notices stay.

## Review

Lean's kernel checks every proof, AxiomMath's included.  It does not check that a definition means what its
source means.  AxiomMath reviewed only its part StacksCore; StacksFrontier is written by AI and not reviewed,
and holds all but one of the AxiomMath definitions our statements rest on.  So they are read here:

- [the trusted base](../artifacts/trusted-base/README.md) lists every definition a statement depends on;
- [`AXIOMMATH_MAP.md`](AXIOMMATH_MAP.md) compares AxiomMath's with the Stacks Project and the manuscripts;
- [`INTERIOR.md`](../artifacts/trusted-base/INTERIOR.md) reads the auxiliary ones;
- [`AXIOMMATH_TAGS.md`](AXIOMMATH_TAGS.md) gives AxiomMath's declarations for each Stacks tag the manuscripts
  cite.

No AxiomMath definition of the trusted base is unread.
