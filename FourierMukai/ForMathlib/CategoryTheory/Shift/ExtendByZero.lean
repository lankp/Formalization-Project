/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.ExtendByZero
public import FourierMukai.ForMathlib.CategoryTheory.Shift.ExtendFamily
public import FourierMukai.ForMathlib.CategoryTheory.Shift.SignedShift
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Transformations from the identity to the shift that are concentrated at one object

Let `C` be an additive category with shifts and `I` a class of objects of `C` whose shifts generate
`C` under finite direct sums, such that `Hom(X, Y⟦n⟧) = 0` for `X`, `Y` in `I` and `n < 0` or `n ≥
2`, as for the coherent sheaves on a smooth curve. Let `Z` be an object of `I`. A morphism `e : Z ⟶
Z⟦1⟧` that commutes with the endomorphisms of `Z`, and that is annihilated by the morphisms between
`Z` and the objects of `I` not isomorphic to `Z`, extends to a transformation `𝟭 ⟶ [1]` that
commutes with the shifts and vanishes at the objects of `I` not isomorphic to `Z`. This is the
construction of [CS12, proof of Proposition 2.3].

The shift `[1]` carries the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the sign
`(-1)^(m * n)`, for which it is a triangulated functor.

## Main results

* `CategoryTheory.exists_natTrans_shift_one`: the transformation.
* `CategoryTheory.exists_notMem_of_app_ne_zero`: infinitely many transformations concentrated at
  different objects do not lie in a finite-dimensional space.

## References

* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Proposition 2.3.
-/

public section

namespace CategoryTheory

open Limits

section Shift

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

attribute [local instance] shiftFunctorSignedCommShift

/-- **A morphism `e : Z ⟶ Z⟦1⟧` extends to a transformation `𝟭 ⟶ [1]` that commutes with the
shifts** and vanishes at the other objects of `I`. -/
theorem exists_natTrans_shift_one {I : ObjectProperty C}
    (hP : ∀ X, (I.shiftClosure ℤ).IdSumFactors X)
    (hI : ∀ ⦃X Y : C⦄, I X → I Y → ∀ n : ℤ, n < 0 ∨ 2 ≤ n → Subsingleton (X ⟶ Y⟦n⟧))
    {Z : C} (hZ : I Z) (e : Z ⟶ Z⟦(1 : ℤ)⟧) (hend : ∀ f : Z ⟶ Z, f ≫ e = e ≫ f⟦(1 : ℤ)⟧')
    (hto : ∀ X, I X → IsEmpty (X ≅ Z) → ∀ f : X ⟶ Z, f ≫ e = 0)
    (hfrom : ∀ X, I X → IsEmpty (X ≅ Z) → ∀ f : Z ⟶ X, e ≫ f⟦(1 : ℤ)⟧' = 0) :
    ∃ ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ), NatTrans.CommShift ζ ℤ ∧ ζ.app Z = e ∧
      ∀ X, I X → IsEmpty (X ≅ Z) → ζ.app X = 0 := by
  let a (X : C) (_ : I X) : (𝟭 C).obj X ⟶ (shiftFunctor C (1 : ℤ)).obj X :=
    extendByZero (F := 𝟭 C) (G := shiftFunctor C (1 : ℤ)) e X
  have ha ⦃X Y : C⦄ (hX : I X) (hY : I Y) (f : X ⟶ Y) :
      (𝟭 C).map f ≫ a Y hY = a X hX ≫ (shiftFunctor C (1 : ℤ)).map f :=
    extendByZero_naturality hend hto hfrom hX hY f
  have hn ⦃X Y : C⦄ (hX : I X) (hY : I Y) (n : ℤ) (h0 : n ≠ 0) : Subsingleton (X ⟶ Y⟦n⟧) ∨
      Subsingleton ((𝟭 C).obj X ⟶ ((shiftFunctor C (1 : ℤ)).obj Y)⟦n⟧) := by
    by_cases h1 : n = 1
    · subst h1
      have : Subsingleton ((𝟭 C).obj X ⟶ (shiftFunctor C (2 : ℤ)).obj Y) := hI hX hY 2 (.inr le_rfl)
      exact .inr ((shiftFunctorAdd' C (1 : ℤ) 1 2 (by lia)).app Y).symm.homToEquiv.subsingleton
    · exact .inl (hI hX hY n (by lia))
  refine ⟨NatTrans.ofShiftClosure ha hn hP, inferInstance, ?_, fun X hX hXZ ↦ ?_⟩
  · exact (NatTrans.ofShiftClosure_app ha hn hP hZ).trans (extendByZero_self hend)
  · exact (NatTrans.ofShiftClosure_app ha hn hP hX).trans (extendByZero_of_isEmpty hXZ)

end Shift

section Linear

universe v₁ v₂ u₁ u₂

variable {k : Type*} [Field k] {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [Linear k D] {F G : C ⥤ D}

/-- Infinitely many transformations `ζ i : F ⟶ G`, each nonzero at an object where the others
vanish, do not all lie in a finite-dimensional space. -/
theorem exists_notMem_of_app_ne_zero {ι : Type*} [Infinite ι] (Z : ι → C) (ζ : ι → (F ⟶ G))
    (hne : ∀ i, (ζ i).app (Z i) ≠ 0) (h : ∀ i j, i ≠ j → (ζ i).app (Z j) = 0)
    (V : Submodule k (F ⟶ G)) [FiniteDimensional k V] : ∃ i, ζ i ∉ V := by
  by_contra hV
  push Not at hV
  have hli : LinearIndependent k ζ := by
    rw [linearIndependent_iff']
    intro s c hs i hi
    have h' := congr_arg (NatTrans.appLinearMap (R := k) (Z i)) hs
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ by
      rw [map_smul, NatTrans.appLinearMap_apply, h j i hj, smul_zero], map_smul] at h'
    exact (smul_eq_zero.1 h').resolve_right (hne i)
  have : LinearIndependent k (fun i ↦ (⟨ζ i, hV i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hli
  have := this.finite
  exact not_finite ι

end Linear

end CategoryTheory
