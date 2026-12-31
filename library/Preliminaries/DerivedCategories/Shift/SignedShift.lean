/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# The shift as a triangulated functor

Let `C` be a preadditive category with a shift by `ℤ`. For an integer `n`, the functor `X ↦ X⟦n⟧`
commutes with the shifts through the isomorphisms `(X⟦m⟧)⟦n⟧ ≅ (X⟦n⟧)⟦m⟧` that are the canonical
ones multiplied by the sign `(-1)^(m * n)`. If `C` is pretriangulated, the shift functor with this
structure is a triangulated functor.

## Main definitions

* `CategoryTheory.shiftFunctorSignedCommShift`: the structure.
* `CategoryTheory.shiftAdjunction`: the shift by `n` is left adjoint to the shift by `-n`.

## Main results

* `CategoryTheory.isTriangulated_shiftFunctor`: the shift by `n` is a triangulated functor.
* `CategoryTheory.instCommShiftShiftAdjunction`: the adjunction commutes with the shifts.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits Pretriangulated

universe v u

variable (C : Type u) [Category.{v} C] [HasShift C ℤ]

private theorem shiftFunctorComm_zero_left_hom_app (n : ℤ) (X : C) :
    (shiftFunctorComm C 0 n).hom.app X =
      ((shiftFunctorZero C ℤ).hom.app X)⟦n⟧' ≫ (shiftFunctorZero C ℤ).inv.app (X⟦n⟧) := by
  rw [← shiftFunctorComm_symm C n 0, Iso.symm_hom,
    ← cancel_epi ((shiftFunctorComm C n 0).hom.app X),
    Iso.hom_inv_id_app, shiftFunctorComm_zero_hom_app, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app]
  simp

private theorem shiftFunctorComm_add_left_hom_app (n a b : ℤ) (X : C) :
    (shiftFunctorComm C (a + b) n).hom.app X =
      ((shiftFunctorAdd C a b).hom.app X)⟦n⟧' ≫ (shiftFunctorComm C b n).hom.app (X⟦a⟧) ≫
        ((shiftFunctorComm C a n).hom.app X)⟦b⟧' ≫ (shiftFunctorAdd C a b).inv.app (X⟦n⟧) := by
  have h := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app n a b X
  rw [← shiftFunctorComm_symm C n (a + b), ← shiftFunctorComm_symm C n a,
    ← shiftFunctorComm_symm C n b, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom,
    ← cancel_epi ((shiftFunctorComm C n (a + b)).hom.app X), Iso.hom_inv_id_app, reassoc_of% h,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  have e : (shiftFunctor C b).map (𝟙 ((shiftFunctor C n ⋙ shiftFunctor C a).obj X)) = 𝟙 _ :=
    (shiftFunctor C b).map_id _
  rw [e]
  refine Eq.trans (Iso.hom_inv_id_app (shiftFunctorAdd C a b) (X⟦n⟧)).symm ?_
  exact congr_arg ((shiftFunctorAdd C a b).hom.app (X⟦n⟧) ≫ ·) (Category.id_comp _).symm

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The isomorphism `(X⟦m⟧)⟦n⟧ ≅ (X⟦n⟧)⟦m⟧`, natural in `X`, that is the canonical one multiplied by
the sign `(-1)^(m * n)`. -/
@[simps!]
def signedShiftFunctorComm (m n : ℤ) :
    shiftFunctor C m ⋙ shiftFunctor C n ≅ shiftFunctor C n ⋙ shiftFunctor C m :=
  NatIso.ofComponents (fun X ↦
    { hom := (m * n).negOnePow • (shiftFunctorComm C m n).hom.app X
      inv := (m * n).negOnePow • (shiftFunctorComm C m n).inv.app X
      hom_inv_id := by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
      inv_hom_id := by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul] })
    fun f ↦ by
      rw [Linear.comp_units_smul, Linear.units_smul_comp, (shiftFunctorComm C m n).hom.naturality]

/-- **The shift by `n` commutes with the shifts**, through the canonical isomorphisms multiplied by
the sign `(-1)^(m * n)`. This is the structure for which it is a triangulated functor. -/
@[instance_reducible]
def shiftFunctorSignedCommShift (n : ℤ) : (shiftFunctor C n).CommShift ℤ where
  commShiftIso m := signedShiftFunctorComm C m n
  commShiftIso_zero := by
    ext X
    simp [shiftFunctorComm_zero_left_hom_app]
  commShiftIso_add a b := by
    ext X
    simp only [signedShiftFunctorComm_hom_app, shiftFunctorComm_add_left_hom_app,
      Functor.CommShift.isoAdd_hom_app, Functor.map_units_smul, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul, add_mul, Int.negOnePow_add]

attribute [local instance] shiftFunctorSignedCommShift

/-- The isomorphism `(X⟦m⟧)⟦n⟧ ≅ (X⟦n⟧)⟦m⟧` through which the shift by `n` commutes with the shift
by `m` is the canonical one multiplied by the sign `(-1)^(m * n)`. -/
theorem shiftFunctorSigned_commShiftIso_hom_app (m n : ℤ) (X : C) :
    ((shiftFunctor C n).commShiftIso m).hom.app X =
      (m * n).negOnePow • (shiftFunctorComm C m n).hom.app X :=
  signedShiftFunctorComm_hom_app C m n X

/-- **The shift by `n` is a triangulated functor**, for the structure
`CategoryTheory.shiftFunctorSignedCommShift`. -/
theorem isTriangulated_shiftFunctor [HasZeroObject C] [Pretriangulated C] (n : ℤ) :
    (shiftFunctor C n).IsTriangulated where
  map_distinguished T hT := by
    let e : T.obj₂⟦n⟧ ≅ T.obj₂⟦n⟧ :=
      { hom := n.negOnePow • 𝟙 _
        inv := n.negOnePow • 𝟙 _
        hom_inv_id := by simp [Linear.comp_units_smul, smul_smul]
        inv_hom_id := by simp [Linear.comp_units_smul, smul_smul] }
    refine isomorphic_distinguished _ (T.shift_distinguished hT n) _
      (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_)
    · change T.mor₁⟦n⟧' ≫ (n.negOnePow • 𝟙 _) = 𝟙 _ ≫ (n.negOnePow • T.mor₁⟦n⟧')
      rw [Linear.comp_units_smul, Category.comp_id, Category.id_comp]
    · change T.mor₂⟦n⟧' ≫ 𝟙 _ = (n.negOnePow • 𝟙 _) ≫ (n.negOnePow • T.mor₂⟦n⟧')
      rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp,
        smul_smul, Int.units_mul_self, one_smul]
    · change (T.mor₃⟦n⟧' ≫ ((shiftFunctor C n).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
          (𝟙 (T.obj₁⟦n⟧))⟦(1 : ℤ)⟧' =
        𝟙 _ ≫ (n.negOnePow • T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁)
      rw [Functor.map_id, Category.id_comp, shiftFunctorSigned_commShiftIso_hom_app, one_mul,
        Linear.comp_units_smul]
      exact Category.comp_id _

/-- The commutation of the shift by `m` with the shift by `n` is inverse to that of the shift by `n`
with the shift by `m`. -/
theorem shiftFunctorSigned_commShiftIso_inv_app (m n : ℤ) (X : C) :
    ((shiftFunctor C m).commShiftIso n).inv.app X =
      ((shiftFunctor C n).commShiftIso m).hom.app X := by
  rw [shiftFunctorSigned_commShiftIso_hom_app, ← shiftFunctorComm_symm C n m, mul_comm]
  exact signedShiftFunctorComm_inv_app C n m X

/-- The unit `X ⟶ (X⟦n⟧)⟦n'⟧` of the equivalence given by the shifts by `n` and `n' = -n` commutes
with the shifts. -/
instance instCommShiftShiftFunctorCompIsoIdInv (n n' : ℤ) (h : n + n' = 0) :
    NatTrans.CommShift (shiftFunctorCompIsoId C n n' h).inv ℤ where
  shift_comm m := by
    ext X
    have h' := (shiftFunctor C m).map_shiftFunctorCompIsoId_inv_app X n n' h
    rw [shiftFunctorSigned_commShiftIso_inv_app, shiftFunctorSigned_commShiftIso_inv_app] at h'
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_id_hom_app, Functor.commShiftIso_comp_hom_app, h']
    exact Category.id_comp _

variable {C} in
/-- A transformation `ζ : 𝟭 ⟶ [1]` that commutes with the shifts satisfies `ζ_X[1] = -ζ_{X[1]}`.
The sign is that of the structure `CategoryTheory.shiftFunctorSignedCommShift` of the shift by `1`.
-/
theorem shift_app_eq_neg_app_shift (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) [NatTrans.CommShift ζ ℤ]
    (X : C) : (ζ.app X)⟦(1 : ℤ)⟧' = -ζ.app (X⟦(1 : ℤ)⟧) := by
  have h := NatTrans.shift_app_comm ζ (1 : ℤ) X
  rw [Functor.commShiftIso_id_hom_app, shiftFunctorSigned_commShiftIso_hom_app,
    shiftFunctorComm_eq_refl, one_mul, Int.negOnePow_one, Units.neg_smul, one_smul] at h
  simpa using h

variable {C} in
/-- For a transformation `ζ : 𝟭 ⟶ [1]` that commutes with the shifts, the shift by `1` of
`X⟦-1⟧ ⟶ X⟦-1⟧⟦1⟧ ≅ X` is `-ζ`, up to `X ≅ X⟦-1⟧⟦1⟧`. The sign is that of the structure
`CategoryTheory.shiftFunctorSignedCommShift` of the shift by `1`. -/
theorem shiftFunctorCompIsoId_inv_app_comp_shift (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ))
    [NatTrans.CommShift ζ ℤ] (X : C) :
    (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).inv.app X ≫ (ζ.app (X⟦(-1 : ℤ)⟧) ≫
      (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).hom.app X)⟦(1 : ℤ)⟧' = -ζ.app X := by
  let e := (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).app X
  have h' : ζ.app X ≫ e.inv⟦(1 : ℤ)⟧' = e.inv ≫ ζ.app (X⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧) :=
    (ζ.naturality e.inv).symm
  have h'' : e.inv⟦(1 : ℤ)⟧' ≫ e.hom⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, e.inv_hom_id, Functor.map_id]
  change e.inv ≫ (ζ.app (X⟦(-1 : ℤ)⟧) ≫ e.hom)⟦(1 : ℤ)⟧' = _
  rw [Functor.map_comp, shift_app_eq_neg_app_shift, Preadditive.neg_comp, Preadditive.comp_neg,
    ← Category.assoc, ← h', Category.assoc, h'']
  exact congr_arg Neg.neg (Category.comp_id (ζ.app X))

/-- The shift by `n` is left adjoint to the shift by `n' = -n`. -/
def shiftAdjunction (n n' : ℤ) (h : n + n' = 0) : shiftFunctor C n ⊣ shiftFunctor C n' :=
  (shiftEquiv' C n n' h).toAdjunction

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- The adjunction between the shifts by `n` and `n'` is that of Mathlib's equivalence
`shiftEquiv'`. -/
theorem shiftAdjunction_eq (n n' : ℤ) (h : n + n' = 0) :
    shiftAdjunction C n n' h = (shiftEquiv' C n n' h).toAdjunction :=
  rfl

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- The counit of the adjunction between the shifts by `n` and `n'` is the isomorphism
`X⟦n'⟧⟦n⟧ ≅ X`. -/
theorem shiftAdjunction_counit_app (n n' : ℤ) (h : n + n' = 0) (X : C) :
    (shiftAdjunction C n n' h).counit.app X =
      (shiftFunctorCompIsoId C n' n (by lia)).hom.app X := rfl

/-- **The adjunction between the shifts by `n` and `-n` commutes with the shifts.** -/
instance instCommShiftShiftAdjunction (n n' : ℤ) (h : n + n' = 0) :
    (shiftAdjunction C n n' h).CommShift ℤ :=
  Adjunction.CommShift.mk' _ _ (instCommShiftShiftFunctorCompIsoIdInv C n n' h)

end CategoryTheory
