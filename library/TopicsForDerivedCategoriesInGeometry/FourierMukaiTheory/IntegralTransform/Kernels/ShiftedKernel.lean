/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Shift.SignedShiftComparison
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Characterizations
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.DiagonalShift
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.KernelTriangle

/-!
# Transforms with a shifted kernel

The integral transform with kernel `K⟦n⟧` is the transform with kernel `K` followed by the shift by
`n`. This isomorphism commutes with the shifts, if the shift by `n` is regarded as a triangulated
functor through the canonical isomorphisms `(X⟦m⟧)⟦n⟧ ≅ (X⟦n⟧)⟦m⟧` multiplied by `(-1)^(m * n)`. In
particular the transform with kernel `RΔ_*𝒪_Y⟦n⟧` is, on `D_qc(Y)`, isomorphic to the shift by `n`,
as triangulated functors.

## Main definitions

* `DCAG.IntegralTransform.diagShiftTrans`: the comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n`.

## Main results

* `DCAG.IntegralTransform.commShift_spanTransformShiftIso`:
  `Φ_{K⟦n⟧} ≅ Φ_K ⋙ shiftFunctor n` commutes with the shifts.
* `DCAG.IntegralTransform.commShift_diagShiftTrans`,
  `DCAG.IntegralTransform.isIso_diagShiftTrans_app`: the comparison for the diagonal
  commutes with the shifts and is invertible at the objects of `D_qc(Y)`.
* `DCAG.IntegralTransform.diagShiftTrans_app`: its components are `diagShiftCounit`.

## References

* [GL26] Lemma 2.25 (`lem:funct_on_kernel`), Example-Claim C.4 (`cmp:ex:unit`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] shiftFunctorSignedCommShift

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

private theorem comp_eq_id_comp_comp {C : Type*} [Category* C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Z ⟶ Z) (hi : i = 𝟙 Z) : f ≫ g = 𝟙 X ≫ ((f ≫ 𝟙 Y ≫ g ≫ 𝟙 Z) ≫ 𝟙 Z) ≫ i := by
  simp [hi]

/-- **`Φ_{K⟦n⟧} ≅ Φ_K ⋙ shiftFunctor n` commutes with the shifts**, for the sign `(-1)^(m * n)` in
the structure of the shift by `n`. -/
instance commShift_spanTransformShiftIso {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁)
    (q : W ⟶ Y₂) (K : D B S hS W) (n : ℤ) :
    NatTrans.CommShift (spanTransformShiftIso p q K n).hom ℤ := by
  let _ : (tensor W).CommShift₂Int := (smallEtaleDerivedTensorProduct B S hS W).commShift₂
  let a := (tensor W).flipObjShiftIso K n
  have ha : NatTrans.CommShift a.hom ℤ := Functor.commShift_flipObjShiftIso (tensor W) K n
  let b : shiftFunctor (D B S hS W) n ⋙ push q ≅ push q ⋙ shiftFunctor (D B S hS Y₂) n :=
    (push q).commShiftIso n
  have hb : NatTrans.CommShift b.hom ℤ := Functor.commShift_commShiftIso_hom (push q) n
  let c : pull p ⋙ (tensor W).flip.obj (K⟦n⟧) ⋙ push q ⟶
      (pull p ⋙ (tensor W).flip.obj K ⋙ push q) ⋙ shiftFunctor (D B S hS Y₂) n :=
    Functor.whiskerLeft (pull p) (Functor.whiskerRight a.hom (push q) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft ((tensor W).flip.obj K) b.hom ≫
        (Functor.associator _ _ _).inv) ≫ (Functor.associator _ _ _).inv
  have hc : NatTrans.CommShift c ℤ := inferInstance
  have h₁ := spanTransformIsoComp_hom_commShift p q (K⟦n⟧)
  have h₂ : NatTrans.CommShift (spanTransformIsoComp p q K).inv ℤ := inferInstance
  have h : (spanTransformShiftIso p q K n).hom = (spanTransformIsoComp p q (K⟦n⟧)).hom ≫ c ≫
      Functor.whiskerRight (spanTransformIsoComp p q K).inv (shiftFunctor (D B S hS Y₂) n) := by
    ext F
    simp only [NatTrans.comp_app, spanTransformIsoComp_hom_app, Functor.whiskerRight_app,
      spanTransformIsoComp_inv_app, c, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, a, b]
    exact (Functor.commShiftIso_comp_hom_app ((tensor W).obj ((pull p).obj F)) (push q) n K).trans
      (comp_eq_id_comp_comp _ _ _ (CategoryTheory.Functor.map_id _ _))
  rw [h]
  infer_instance

section Diagonal

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- **The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n`** on `D(𝒪_Y)`. -/
def diagShiftTrans (n : ℤ) :
    transformOver f f ((diagKernel f)⟦n⟧) ⟶ shiftFunctor (D B S hS Y) n :=
  (spanTransformShiftIso (pullback.fst f f) (pullback.snd f f) (diagKernel f) n).hom ≫
    Functor.whiskerRight (diagTransLeft f) (shiftFunctor (D B S hS Y) n) ≫
      (Functor.leftUnitor _).hom

/-- **The comparison `Φ_{RΔ_*𝒪_Y⟦n⟧} ⟶ shiftFunctor n` commutes with the shifts**, for the sign
`(-1)^(m * n)` in the structure of the shift by `n`. -/
instance commShift_diagShiftTrans (n : ℤ) : NatTrans.CommShift (diagShiftTrans f n) ℤ := by
  have h₁ := commShift_spanTransformShiftIso (pullback.fst f f) (pullback.snd f f) (diagKernel f) n
  have h₀ : NatTrans.CommShift (diagTransLeft f) ℤ := inferInstance
  have h₂ : NatTrans.CommShift (Functor.whiskerRight (diagTransLeft f)
      (shiftFunctor (D B S hS Y) n) ≫ (Functor.leftUnitor _).hom) ℤ := inferInstance
  exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- **`Φ_{RΔ_*𝒪_Y⟦n⟧}` is the shift by `n` on `D_qc(Y)`**: the comparison is invertible at the
objects of `D_qc(Y)`, if `f` is proper. -/
theorem isIso_diagShiftTrans_app (hf : IsProperHom f) (n : ℤ) {E : D B S hS Y} (hE : Dqc Y E) :
    IsIso ((diagShiftTrans f n).app E) := by
  have h₁ := isIso_diagTransLeft_app f hf hE
  have h₂ : IsIso ((shiftFunctor (D B S hS Y) n).map ((diagTransLeft f).app E)) :=
    Functor.map_isIso _ _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    ((spanTransformShiftIso (pullback.fst f f) (pullback.snd f f) (diagKernel f) n).app E).isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (inferInstanceAs (IsIso (𝟙 _))))

/-- **The comparison `Φ_{RΔ_*𝒪⟦n⟧}(A) ⟶ A⟦n⟧` is `diagShiftCounit`.** -/
theorem diagShiftTrans_app (n : ℤ) (A : D B S hS Y) :
    (diagShiftTrans f n).app A = diagShiftCounit f n A := by
  rw [diagShiftCounit_eq, ← diagTransLeft_app]
  exact congr_arg (_ ≫ ·) (Category.comp_id _)

end Diagonal

end DCAG.IntegralTransform
