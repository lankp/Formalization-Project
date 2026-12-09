# Policy: building on AxiomMath/Stacks

**Rule.**  The library builds on Mathlib and on AxiomMath/Stacks, the Axiom Math formalization of
the Stacks Project (<https://github.com/AxiomMath/Stacks>, Apache-2.0), used as an extension of
Mathlib: Mathlib first, then AxiomMath, then what is proved here (`AGENTS.md`, hard rule 5).  No
theorem is taken as a hypothesis (`AGENTS.md`, hard rule 2): an AxiomMath theorem is used by its
name.

## AxiomMath in `StacksProject/`

AxiomMath's code is the folder `StacksProject/` of this repository, merged from the remote
`upstream` with `git merge -Xsubtree=StacksProject` (commit
`f56a316ddf7a930906d88b78d6f9a2668cffd0cf`, Lean/Mathlib `v4.35.0`), with its history, `LICENSE`
and authors intact.  Its files change here only to correct a definition or a statement (`AGENTS.md`, hard rule
8): each change is a row of [`AXIOMMATH_EDITS.md`](AXIOMMATH_EDITS.md) and is offered to
AxiomMath.  Our package, the repository root, requires it by
path (`path = "StacksProject"` in `lakefile.toml`); the only dependency fetched from outside the
repository is Mathlib, at the revision of `StacksProject/lake-manifest.json`.

* **Merging `upstream`** moves Lean and Mathlib too: after the merge, `lean-toolchain` becomes
  `StacksProject/lean-toolchain`, and the Mathlib revision in `lakefile.toml` (and
  `lake-manifest.json`) that of `StacksProject/lake-manifest.json`.  Then the whole library is
  built and verified, as for a Mathlib update (`AGENTS.md`, "Git and the Swarm").
* **What AxiomMath lacks** about its own notions goes in `FourierMukai/ForStacks/`, at
  AxiomMath's paths and in its namespaces (`AGENTS.md`, "Naming & API Design"), as a candidate
  for a pull request upstream.
* **Credit.**  A docstring whose proof rests on an AxiomMath theorem names the declaration and
  its Stacks tag; a module whose mathematics rests on a tag says so in its header.

## Review

Every proof, AxiomMath's included, is checked by Lean's kernel, whoever wrote it, and the axiom
audits allow only `propext`, `Classical.choice` and `Quot.sound`.  What a proof cannot certify is
that a statement means what its source means: that rests on the definitions the pinned statements
use.  AxiomMath's code is in two tiers, **StacksCore** (reviewed by AxiomMath) and
**StacksFrontier** (written by AI, not reviewed); every AxiomMath definition the manuscripts' notions use
is in StacksFrontier.  These definitions are part of the trusted base: each is read against the
Stacks Project and the manuscripts, with a verdict, in [`AXIOMMATH_MAP.md`](AXIOMMATH_MAP.md), which is
the list for the maintainer's review.  The trusted base itself, every constant on which the meaning
of a manuscript result's statement depends, is listed in
[`artifacts/trusted-base/`](../artifacts/trusted-base/README.md).  The Stacks tags the manuscripts cite,
with the AxiomMath declarations for each, are in [`AXIOMMATH_TAGS.md`](AXIOMMATH_TAGS.md).

## The current split: `FourierMukaiSpaces` and `FourierMukaiFull`

The default target (`lake build`: `FourierMukai`) does not import AxiomMath.  Two root files
do, split only to keep the everyday build small:

* **`FourierMukaiSpaces`** imports the AxiomMath modules listed in
  `scripts/axiommath/spaces-imports.txt`: AxiomMath's definitions (algebraic spaces, the small
  étale site, `D(𝒪_X)`, `D_QCoh`, `Lf^*`, `Rf_*`, `⊗^L`, `Perf`, support) and the theorems that
  come with a small closure (about 6 750 AxiomMath modules, without
  `StacksFrontier.RingTheory.MilnorPatching.Relative`, the module that needs the most memory;
  `scripts/axiommath/closure.py <AxiomMath checkout> <Module>` counts a closure, the checkout
  being `StacksProject`).  An AxiomMath **theorem** outside it is a **tagged input**: a
  `def …Input : Prop` in `FourierMukai/AlgebraicSpace/Inputs.lean` or in the `…Inputs.lean` of
  an area, whose docstring gives the Stacks tag, the AxiomMath declaration and its file, and
  whose statement is AxiomMath's verbatim.  A theorem of `FourierMukaiSpaces` that uses it takes
  it as a hypothesis.
* **`FourierMukaiFull`** imports the AxiomMath theorems themselves and proves every tagged input
  from the declaration it names (`FourierMukai/AlgebraicSpace/Discharge.lean` and the
  `…Discharge.lean` files of each area); the results over algebraic spaces are stated there
  unconditionally.  Its AxiomMath closure has about 19 000 modules, `MilnorPatching.Relative`
  included.

Wave A removes the split: it merges each `…Inputs.lean` module with its `…Discharge.lean` twin,
so that each theorem uses the AxiomMath theorem by name and the `…Input` and `…Statement`
premises disappear.  The named inputs of the older layer `FourierMukai/Scheme/` and of
`FourierMukai/CategoricalPreliminaries/` are listed in [`OPEN_INPUTS.md`](OPEN_INPUTS.md).

## Build cost

The full AxiomMath closure of the library takes about 17 hours to build and peaks near 25 GB
(16 GB of memory and 16 GB of swap, `vm.max_map_count=262144`; `AGENTS.md`, "Build & Lint
Workflow").  It is built in a persistent session, one heavy build at a time
(`scripts/axiommath/build.sh`, `complete_build.sh`, `governor.sh`); a worker session cannot
rebuild it, so a task on the merged library runs in a session that already holds the build.  Lake keeps
AxiomMath's build outputs in `StacksProject/.lake/build`, ours in `.lake/build`.
