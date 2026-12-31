/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Preliminaries.DerivedCategories.RightDerivedBiprod

/-!
# The endomorphism algebra of a sum of three objects

Let `R` be a commutative ring and let `X` be an object of an `R`-linear category whose
endomorphisms are the scalars, so that `End(X)` has rank `1`.  If the scalars act faithfully on
`G(X)` and `H(X)`, for linear endofunctors `G` and `H`, then the three projections of
`X ⊕ G(X) ⊕ H(X)` are linearly independent, so its endomorphism algebra has rank at least `3`.
Hence the functor `𝟭 ⊕ (G ⊕ H)` is not bijective on the endomorphisms of `X`.

## Main results

* `CategoryTheory.Functor.instLinearBiprod`: a sum of two linear functors is linear (AxiomMath's
  `CategoryTheory.Functor.additive_biprod` for "additive").
* `CategoryTheory.three_le_rank_end_biprod`: the rank of `End(X ⊕ G(X) ⊕ H(X))` is at least `3`.
* `CategoryTheory.not_bijective_map_id_biprod`: `𝟭 ⊕ (G ⊕ H)` is not bijective on `End(X)`.
-/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts D] (R : Type*) [CommRing R] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R D]

/-- A sum of two linear functors is linear. -/
instance Functor.instLinearBiprod (F G : C ⥤ D) [F.Linear R] [G.Linear R] : (F ⊞ G).Linear R where
  map_smul f r := by
    simp only [Functor.biprod_map_eq, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      smul_add]

variable [HasBinaryBiproducts C] {R} [Nontrivial R] {X : C} {G H : C ⥤ C}
  (hX : ∀ r : R, r • 𝟙 X = 0 → r = 0) (hG : ∀ r : R, r • 𝟙 (G.obj X) = 0 → r = 0)
  (hH : ∀ r : R, r • 𝟙 (H.obj X) = 0 → r = 0)

include hX hG hH

/-- The rank of the endomorphism algebra of `X ⊕ G(X) ⊕ H(X)` is at least `3` if the scalars act
faithfully on the three summands: the three projections are linearly independent. -/
theorem three_le_rank_end_biprod :
    3 ≤ Module.rank R ((𝟭 C ⊞ (G ⊞ H)).obj X ⟶ (𝟭 C ⊞ (G ⊞ H)).obj X) := by
  let e : Fin 3 → (𝟭 C ⊞ (G ⊞ H) ⟶ 𝟭 C ⊞ (G ⊞ H)) :=
    ![biprod.fst ≫ biprod.inl, biprod.snd ≫ biprod.fst ≫ biprod.inl ≫ biprod.inr,
      biprod.snd ≫ biprod.snd ≫ biprod.inr ≫ biprod.inr]
  have h : LinearIndependent R fun i ↦ (e i).app X := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    rw [Fin.sum_univ_three] at hg
    have key {F : C ⥤ C} (ι : F ⟶ 𝟭 C ⊞ (G ⊞ H)) (π : 𝟭 C ⊞ (G ⊞ H) ⟶ F) :
        g 0 • (ι ≫ e 0 ≫ π).app X + g 1 • (ι ≫ e 1 ≫ π).app X + g 2 • (ι ≫ e 2 ≫ π).app X = 0 := by
      simpa [Preadditive.comp_add, Preadditive.add_comp] using
        congrArg (fun a ↦ ι.app X ≫ a ≫ π.app X) hg
    have h₀ := key biprod.inl biprod.fst
    have h₁ := key (biprod.inl ≫ biprod.inr) (biprod.snd ≫ biprod.fst)
    have h₂ := key (biprod.inr ≫ biprod.inr) (biprod.snd ≫ biprod.snd)
    intro i
    fin_cases i
    · exact hX _ (by simpa [e] using h₀)
    · exact hG _ (by simpa [e] using h₁)
    · exact hH _ (by simpa [e] using h₂)
  simpa using h.cardinal_lift_le_rank

/-- **Comparison of endomorphism algebras**: if the endomorphisms of `X` are the scalars and the
scalars act faithfully on `G(X)` and `H(X)`, then `End(X)` has rank `1` and `End(X ⊕ G(X) ⊕ H(X))`
has rank at least `3`, so the functor `𝟭 ⊕ (G ⊕ H)` is not bijective on the endomorphisms
of `X`. -/
theorem not_bijective_map_id_biprod [G.Additive] [H.Additive]
    [G.Linear R] [H.Linear R] (hX' : Function.Surjective fun r : R ↦ r • 𝟙 X) :
    ¬ Function.Bijective ((𝟭 C ⊞ (G ⊞ H)).map : (X ⟶ X) → _) := by
  intro h
  have h₁ : Function.Bijective fun r : R ↦ r • 𝟙 X :=
    ⟨(injective_iff_map_eq_zero (LinearMap.toSpanSingleton R _ (𝟙 X))).2 hX, hX'⟩
  have e := (LinearEquiv.ofBijective ((𝟭 C ⊞ (G ⊞ H)).mapLinearMap R) h).rank_eq
  have h₂ := three_le_rank_end_biprod hX hG hH
  rw [← e, Module.rank_of_bijective_toSpanSingleton (x := 𝟙 X) h₁] at h₂
  exact absurd h₂ (by norm_num)

end CategoryTheory
