/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Shift.SignedShiftComparison
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transformations from the identity to the shift under an equivalence

Let `E` be an equivalence that commutes with the shifts. A transformation `ζ : 𝟭 ⟶ [n]` of the
source defines a transformation of the target, `E⁻¹` followed by `ζ` and `E`. If `ζ` commutes with
the shifts, so does its conjugate; for linear equivalences the conjugate is linear and injective in
`ζ`.

## Main definitions

* `CategoryTheory.Equivalence.conjShift`: the conjugate.

## Main results

* `CategoryTheory.Equivalence.commShift_conjShift`: it commutes with the shifts.
* `CategoryTheory.Equivalence.exists_natTrans_shift_notMem`: if no finite-dimensional space contains
  all transformations `𝟭 ⟶ [n]` that commute with the shifts, the same holds for an equivalent
  category.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Equivalence

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [HasShift C ℤ]
  [HasShift D ℤ] (E : C ≌ D) [E.functor.CommShift ℤ]

attribute [local instance] shiftFunctorSignedCommShift

/-- The conjugate `𝟭 ⟶ [n]` of a transformation `ζ : 𝟭 ⟶ [n]` under an equivalence `E`. -/
def conjShift (n : ℤ) (ζ : 𝟭 C ⟶ shiftFunctor C n) : 𝟭 D ⟶ shiftFunctor D n :=
  E.counitIso.inv ≫ Functor.whiskerLeft E.inverse (E.functor.leftUnitor.inv ≫
    Functor.whiskerRight ζ E.functor ≫ (E.functor.commShiftIso n).hom) ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight E.counitIso.hom (shiftFunctor D n) ≫
        (Functor.leftUnitor _).hom

/-- The conjugate under an equivalence `E` of a transformation `ζ : 𝟭 ⟶ [n]` at an object `Y`: the
composite `Y ≅ E (E⁻¹ Y) ⟶ E ((E⁻¹ Y)⟦n⟧) ≅ (E (E⁻¹ Y))⟦n⟧ ≅ Y⟦n⟧`, whose second morphism is the
image under `E` of the component of `ζ` at `E⁻¹ Y`. -/
theorem conjShift_app (n : ℤ) (ζ : 𝟭 C ⟶ shiftFunctor C n) (Y : D) :
    (E.conjShift n ζ).app Y = E.counitIso.inv.app Y ≫ E.functor.map (ζ.app (E.inverse.obj Y)) ≫
      (E.functor.commShiftIso n).hom.app (E.inverse.obj Y) ≫ (E.counitIso.hom.app Y)⟦n⟧' := by
  simp [conjShift]

/-- For an equivalence `E` that commutes with the shifts, a transformation `𝟭 ⟶ [n]` is determined
by its conjugate under `E`. -/
theorem conjShift_injective (n : ℤ) : Function.Injective (E.conjShift n) := by
  intro ζ ζ' h
  have key (Y : D) : ζ.app (E.inverse.obj Y) = ζ'.app (E.inverse.obj Y) := by
    have hY := congr_app h Y
    rw [conjShift_app, conjShift_app, cancel_epi] at hY
    exact E.functor.map_injective ((cancel_mono _).1 hY)
  ext X
  rw [← cancel_mono ((E.unitIso.hom.app X)⟦n⟧')]
  exact (ζ.naturality (E.unitIso.hom.app X)).symm.trans
    ((congr_arg (E.unitIso.hom.app X ≫ ·) (key _)).trans (ζ'.naturality (E.unitIso.hom.app X)))

variable [Preadditive C] [Preadditive D]

/-- The conjugate of a transformation that commutes with the shifts commutes with the shifts. -/
theorem commShift_conjShift [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [E.functor.Additive] (n : ℤ) (ζ : 𝟭 C ⟶ shiftFunctor C n)
    [NatTrans.CommShift ζ ℤ] : NatTrans.CommShift (E.conjShift n ζ) ℤ := by
  let := E.commShiftInverse ℤ
  have := E.commShift_of_functor ℤ
  unfold conjShift
  infer_instance

variable {k : Type*} [Field k] [Linear k C] [Linear k D] [E.functor.Linear k]

/-- The conjugate under a linear equivalence, as a linear map.  It is injective by
`conjShift_injective`. -/
def conjShiftLinearMap [E.functor.Additive] (n : ℤ) :
    (𝟭 C ⟶ shiftFunctor C n) →ₗ[k] (𝟭 D ⟶ shiftFunctor D n) where
  toFun := E.conjShift n
  map_add' ζ ζ' := by
    ext Y
    simp [conjShift_app, Functor.map_add]
  map_smul' a ζ := by
    ext Y
    simp [conjShift_app, Functor.map_smul]

/-- **If no finite-dimensional space contains all transformations `𝟭 ⟶ [n]` of `C` that commute with
the shifts, the same holds for `D`**, for a linear equivalence `C ≌ D` that commutes with the
shifts. -/
theorem exists_natTrans_shift_notMem [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [E.functor.Additive] (n : ℤ)
    (h : ∀ (V : Submodule k (𝟭 C ⟶ shiftFunctor C n)) [FiniteDimensional k V],
      ∃ ζ : 𝟭 C ⟶ shiftFunctor C n, NatTrans.CommShift ζ ℤ ∧ ζ ∉ V)
    (V : Submodule k (𝟭 D ⟶ shiftFunctor D n)) [FiniteDimensional k V] :
    ∃ ζ : 𝟭 D ⟶ shiftFunctor D n, NatTrans.CommShift ζ ℤ ∧ ζ ∉ V := by
  let c := E.conjShiftLinearMap (k := k) n
  have : FiniteDimensional k (V.comap c) :=
    FiniteDimensional.of_injective (c.restrict fun _ hζ ↦ hζ) fun a b hab ↦
      Subtype.ext (E.conjShift_injective n (congr_arg Subtype.val hab))
  obtain ⟨ζ, hζ, hV⟩ := h (V.comap c)
  exact ⟨E.conjShift n ζ, E.commShift_conjShift n ζ, hV⟩

end CategoryTheory.Equivalence
