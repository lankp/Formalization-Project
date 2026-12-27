/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# The birational transform of a divisor on a normal model

Let `X` be a separated integral Noetherian scheme.  A prime divisor of a model of `X` has at most
one birational transform on another model.  This defines the birational transform of a divisor.

## Main definitions

* `AlgebraicGeometry.NormalModel.birationalTransform`: the birational transform of a divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.7.

## Tags

normal model, birational transform
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [X.IsSeparated] {R : Type*} [Zero R]

open scoped Classical in
/-- **Definition 10.7** (`def:klt-models-transforms`), the birational transform on `V'` of a divisor
`B` on `V`: its coefficient along the birational transform of `P` is the coefficient of `B` along
`P`, and it is zero along the other prime divisors.

Source statement: "Let $B$ be a $\mathbb{Q}$-divisor on $V$. Its \textbf{birational transform} on
$V^\prime$ is the $\mathbb{Q}$-divisor whose coefficient along a prime divisor $P^\prime$ is
$\operatorname{coeff}_P(B)$ if $P^\prime$ is the birational transform of a prime divisor $P$ of $V$,
and zero otherwise. By \Cref{lem:klt-models-transforms}\eqref{lem:klt-models-transforms-unique},
this is well defined."

The coefficients are in any type with a zero.  The coefficients are given by
`AlgebraicGeometry.NormalModel.birationalTransform_apply` and
`AlgebraicGeometry.NormalModel.birationalTransform_apply_eq_zero`. -/
@[paper Lan26m "def:klt-models-transforms"]
noncomputable def birationalTransform (V V' : NormalModel X) (B : AlgebraicCycle V.scheme R) :
    AlgebraicCycle V'.scheme R where
  toFun y' := if h : ∃ y : V.scheme, IsBirationalTransform y y' then B h.choose else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    have hB : (Function.support B).Finite := by
      have h := LocallyFiniteSupport.finite_inter_support_of_isCompact (f := B)
        (fun z ↦ B.supportLocallyFiniteWithinDomain' z trivial) (isCompact_univ (X := V.scheme))
      rwa [Set.univ_inter] at h
    have key : ∀ y' ∈ Function.support (fun y' : V'.scheme ↦
        if h : ∃ y : V.scheme, IsBirationalTransform y y' then B h.choose else 0),
        ∃ y ∈ Function.support B, IsBirationalTransform y y' := fun y' hy' ↦ by
      by_cases h : ∃ y : V.scheme, IsBirationalTransform y y'
      · exact ⟨h.choose, by simpa [h] using hy', h.choose_spec⟩
      · exact absurd (by simp [h]) hy'
    choose! f hf hf' using key
    rw [Set.univ_inter]
    exact Set.Finite.of_finite_image (f := f) (hB.subset (Set.image_subset_iff.2 hf))
      fun a ha b hb hab ↦ (hf' a ha).unique' (hab ▸ hf' b hb)

end AlgebraicGeometry.NormalModel
