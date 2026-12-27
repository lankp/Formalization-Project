/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.RelativelyPerfect.Defs
public import FourierMukai.Tags.Attribute

/-!
# `f`-perfect and `f`-quasi-perfect objects over algebraic spaces

GL26, **Definition 4.1** (`def:relative_perf_stacks`) and **Definition 5.1**
(`def:quasi_perf`), over algebraic spaces, with GL26 §2.2's `D_qc`, `D^b_qc`, `Perf`, `Lf^*`,
`Rf_*`, `⊗^L`
(`FourierMukai/AlgebraicSpace/Categories.lean`,
`FourierMukai/AlgebraicSpace/Functors.lean`).  The definitions are in
`FourierMukai/RelativelyPerfect/Defs.lean`.

For a morphism `f : Y ⟶ X` of algebraic spaces and `E ∈ D_qc(Y)`:

* `E` is **`f`-perfect** if `E ⊗^L Lf^*A ∈ D^b_qc(Y)` for every `A ∈ D^b_qc(X)`;
* `E` is **`f`-quasi-perfect** if `Rf_*(E ⊗^L P) ∈ Perf(X)` for every `P ∈ Perf(Y)`.

These are GL26's own notions.  AxiomMath's `IsPerfectRelativeTo` (Stacks 0DKN) is a
different definition (flat, locally of finite presentation, pseudo-coherent with finite Tor
dimension over `X`); the two are compared in [GL26, Remark 6.19 (`rem:comparison_stacks_project`)],
`isPerfectRelativeToCanonical_iff_isRelativelyPerfect`
(`FourierMukai/RelativelyPerfect/StacksComparison.lean`).  Nothing of 0DKN is used here.

## Rendering

GL26 states Definition 4.1 for any morphism of algebraic spaces and Definition 5.1 for a morphism of
quasi-compact quasi-separated algebraic spaces.  The Lean `Prop`s impose the same condition on every
morphism `f`; for Definition 5.1 and quasi-compact quasi-separated `X`, `Y` it is GL26's definition
verbatim.  No hypothesis is added or dropped otherwise.  The definitions use only functors on
`D(𝒪)`.

## References

* [GL26, Definition 4.1]
* [GL26, Definition 5.1]
-/

public section
