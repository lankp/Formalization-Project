/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.BaseChange
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorRetract
public import Preliminaries.CommutativeAlgebra.ChangeOfRings.ExtendScalarsRingIso

/-!
# Base change of a ring in degree zero

Let `E` be the pushout of the homomorphisms `ρ : A → B` and `i : A → D` of commutative rings, with
`g : B → E` and `m : D → E`.  The extension of scalars along `i` of the `A`-module `B` is the
`D`-module `E`, by `1 ⊗ 1 ↦ 1`, and the same holds for the complexes `B[0]` and `E[0]`.

## Main definitions

* `CochainComplex.ExtendScalars.extendRetractModuleIso`,
  `CochainComplex.ExtendScalars.extendRetractComplexIso`: the isomorphisms.

## Main results

* `CochainComplex.ExtendScalars.extendRetractComplexIso_hom_f_mk`: the value on `1 ⊗ b`.
-/

@[expose] public section

open CategoryTheory ModuleCat HomologicalComplex

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

variable {A B D E : Type u} [CommRing A] [CommRing B] [CommRing D] [CommRing E] {ρ : A →+* B}
  {i : A →+* D} {g : B →+* E} {m : D →+* E}
  (hsq : IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom i) (CommRingCat.ofHom g)
    (CommRingCat.ofHom m))

/-- The isomorphism `D ⊗_A B ≅ E` of `D`-modules for a pushout `E`. -/
def extendRetractModuleIso :
    (ModuleCat.extendScalars.{u, u, u} i).obj ((ModuleCat.restrictScalars.{u, u, u} ρ).obj
        (ModuleCat.of B B)) ≅
      (ModuleCat.restrictScalars.{u, u, u} m).obj (ModuleCat.of E E) :=
  (extendScalarsBaseChangeIso ρ i g m hsq).app (ModuleCat.of B B) ≪≫
    (ModuleCat.restrictScalars.{u, u, u} m).mapIso (RingHom.extendScalarsRingIso g)

/-- The isomorphism `D ⊗_A B ≅ E` sends `1 ⊗ b` to the image of `b`. -/
lemma extendRetractModuleIso_hom_mk (b : B) :
    (extendRetractModuleIso hsq).hom (ExtendScalars.mk i 1
      (show (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of B B) from b)) =
        (show E from g b) := by
  have h₁ := extendScalarsBaseChangeIso_hom_app_mk ρ i g m hsq (ModuleCat.of B B) 1 b
  have h₂ := ModuleCat.ExtendScalars.objSelfIso_hom_tmul g (m 1) b
  exact (congrArg (RingHom.extendScalarsRingIso g).hom h₁).trans (h₂.trans (by
    rw [map_one, one_mul]))

/-- The isomorphism `D ⊗_A B[0] ≅ E[0]` of complexes of `D`-modules for a pushout `E`. -/
def extendRetractComplexIso :
    (mapCochainComplex i).obj (retractComplex ρ) ≅ retractComplex m :=
  (singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} i) (ComplexShape.up ℤ) 0).app _ ≪≫
    (single _ (ComplexShape.up ℤ) 0).mapIso (extendRetractModuleIso hsq)

/-- The diagram chase in the proof of `extendRetractComplexIso_hom_f_zero`. -/
private lemma extendRetractComplexIso_hom_f_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z W V : 𝒟}
    (x : X ⟶ Y) (y : Z ≅ Y) (φ : Y ⟶ W) (z : W ⟶ V) :
    (x ≫ y.inv) ≫ y.hom ≫ φ ≫ z = x ≫ φ ≫ z := by
  rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- In degree zero, the isomorphism `D ⊗_A B[0] ≅ E[0]` of complexes is the isomorphism
`D ⊗_A B ≅ E` of `D`-modules, up to the identifications of the terms of the complexes in degree
zero. -/
lemma extendRetractComplexIso_hom_f_zero :
    (extendRetractComplexIso hsq).hom.f 0 =
      (ModuleCat.extendScalars.{u, u, u} i).map (singleObjXSelf (ComplexShape.up ℤ) 0
          ((ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of B B))).hom ≫
        (extendRetractModuleIso hsq).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
  (congrArg₂ (· ≫ ·) (singleMapHomologicalComplex_hom_app_self _ (ComplexShape.up ℤ) 0 _)
      (single_map_f_self (ComplexShape.up ℤ) 0 (extendRetractModuleIso hsq).hom)).trans
    (extendRetractComplexIso_hom_f_diagram _ _ _ _)

/-- The isomorphism `D ⊗_A B[0] ≅ E[0]` sends `1 ⊗ b` to the image of `b`. -/
lemma extendRetractComplexIso_hom_f_mk (b : B) :
    (extendRetractComplexIso hsq).hom.f 0 (ExtendScalars.mk i 1
      (show (retractComplex ρ).X 0 from singleMk (show B from b))) =
        singleMk (show E from g b) := by
  let X := (ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of B B)
  let j := singleObjXSelf (ComplexShape.up ℤ) 0 X
  let e : X := b
  let z := ExtendScalars.mk i 1 (show (retractComplex ρ).X 0 from singleMk e)
  have h₁ : (ModuleCat.extendScalars.{u, u, u} i).map j.hom z = ExtendScalars.mk i 1 e :=
    (ExtendScalars.map_mk _ j.hom 1 (j.inv e)).trans
      (congrArg (ExtendScalars.mk i 1) (congrArg (fun q ↦ q e) j.inv_hom_id))
  have h₂ := (congrArg (extendRetractModuleIso hsq).hom h₁).trans
    (extendRetractModuleIso_hom_mk hsq b)
  exact (congrArg (fun q ↦ q z) (extendRetractComplexIso_hom_f_zero hsq)).trans
    (congrArg (singleMk (ρ := (ModuleCat.restrictScalars.{u, u, u} m).obj (ModuleCat.of E E))) h₂)

end CochainComplex.ExtendScalars
