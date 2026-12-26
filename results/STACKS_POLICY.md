# Building on AxiomMath/Stacks

The library builds on Mathlib and on AxiomMath/Stacks
(<https://github.com/AxiomMath/Stacks>, Apache-2.0), the Axiom Math formalization of the Stacks
Project, used as an extension of Mathlib (`AGENTS.md`, hard rules 2, 5 and 8).

## In the repository

AxiomMath's code is `StacksProject/`, merged from `upstream` with
`git merge -Xsubtree=StacksProject` at commit `f56a316ddf7a930906d88b78d6f9a2668cffd0cf` (Lean and
Mathlib `v4.35.0`), with its history, `LICENSE` and authors.  The root package requires it by path;
Mathlib, at the revision of `StacksProject/lake-manifest.json`, is the only dependency fetched.
Each correction made here is a row of [`AXIOMMATH_EDITS.md`](AXIOMMATH_EDITS.md);
[`AXIOMMATH_USED.md`](AXIOMMATH_USED.md) lists the AxiomMath modules the library uses.

## Review

Lean's kernel checks every proof, AxiomMath's included, and the axiom audits allow only `propext`,
`Classical.choice` and `Quot.sound`.  What no proof certifies is that a statement means what its
source means, which rests on the definitions it uses.  AxiomMath has two parts: **StacksCore**,
reviewed by AxiomMath, and **StacksFrontier**, written by AI and not reviewed; all but one of
the AxiomMath definitions the statements rest on are in StacksFrontier.

* [`artifacts/trusted-base/`](../artifacts/trusted-base/README.md) lists the trusted base: every
  constant on which the meaning of a manuscript result's statement depends, in the library and in the
  statements of `Preprints/`.
* [`AXIOMMATH_MAP.md`](AXIOMMATH_MAP.md) reads its AxiomMath definitions against the Stacks
  Project and the manuscripts, with a verdict, and
  [`INTERIOR.md`](../artifacts/trusted-base/INTERIOR.md) reads the auxiliary ones they are built
  from; no AxiomMath definition of the trusted base is without a row.
* [`AXIOMMATH_TAGS.md`](AXIOMMATH_TAGS.md) gives, for each Stacks tag the manuscripts cite, the
  AxiomMath declarations.

## The two tiers on AxiomMath

* **`FourierMukaiSpaces`** imports the AxiomMath modules of `scripts/axiommath/spaces-imports.txt`
  (algebraic spaces, the small étale site, `D(𝒪_X)`, `D_QCoh`, `Lf^*`, `Rf_*`, `⊗^L`, `Perf`,
  support, and theorems with a small closure; about 6 700 modules).
* **`FourierMukaiFull`** imports the rest (about 18 000 further modules): a module that uses
  one of them is here.

Every theorem uses AxiomMath's by name.  The named hypotheses that remain are in
[`OPEN_INPUTS.md`](OPEN_INPUTS.md).
