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
reviewed by AxiomMath, and **StacksFrontier**, written by AI and not reviewed; every AxiomMath
definition the manuscripts' notions use is in StacksFrontier.

* [`artifacts/trusted-base/`](../artifacts/trusted-base/README.md) lists the trusted base: every
  constant on which the meaning of a manuscript result's statement depends.
* [`AXIOMMATH_MAP.md`](AXIOMMATH_MAP.md) reads each of its AxiomMath definitions against the Stacks
  Project and the manuscripts, with a verdict; the maintainer has confirmed it.
* [`AXIOMMATH_TAGS.md`](AXIOMMATH_TAGS.md) gives, for each Stacks tag the manuscripts cite, the
  AxiomMath declarations.

## The two tiers on AxiomMath

* **`FourierMukaiSpaces`** imports the AxiomMath modules of `scripts/axiommath/spaces-imports.txt`
  (algebraic spaces, the small étale site, `D(𝒪_X)`, `D_QCoh`, `Lf^*`, `Rf_*`, `⊗^L`, `Perf`,
  support, and theorems with a small closure; about 6 750 modules).  An AxiomMath theorem outside
  them is a `def …Input : Prop` in the `…Inputs.lean` of its subject, stating AxiomMath's theorem
  verbatim, with its tag and declaration in the docstring; the theorems that use it take it as a
  hypothesis.
* **`FourierMukaiFull`** imports the rest (about 19 000 modules) and proves each `…Input` from the
  declaration it names, in the `…Discharge.lean` files.

Wave A merges each `…Inputs.lean` with its `…Discharge.lean`, so that every theorem uses
AxiomMath's by name.  The named hypotheses of the older layer are in
[`OPEN_INPUTS.md`](OPEN_INPUTS.md).
