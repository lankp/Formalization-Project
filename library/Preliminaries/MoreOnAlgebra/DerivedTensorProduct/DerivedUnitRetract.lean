/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedCounitComplex
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RetractBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars

/-!
# The unit of derived extension of scalars at a ring in degree zero

Let `E` be the pushout of the homomorphisms `ρ : A → B` and `i : A → D` of commutative rings, with
`i` flat and `g : B → E` bijective: the extension of scalars of `B` along `i` is `B` itself.  Then
the unit `B → D ⊗ᴸ_A B` of the adjunction between derived extension and restriction of scalars along
`i` is an isomorphism of `D(A)`.

## Main results

* `CochainComplex.DerivedExtensionScalars.isIso_unit_app_retractComplex`: the statement.
-/

public section

open CategoryTheory CochainComplex.ExtendScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

universe u

noncomputable section

namespace CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A B D E : Type u} [CommRing A] [CommRing B] [CommRing D] [CommRing E] {ρ : A →+* B}
  {i : A →+* D} {g : B →+* E} {m : D →+* E}
  (hsq : IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom i) (CommRingCat.ofHom g)
    (CommRingCat.ofHom m)) (hg : Function.Bijective g)

include hsq hg in
/-- If `D ⊗_A B = B`, the unit `B[0] ⟶ D ⊗_A B[0]` of the extension of scalars is an isomorphism of
complexes. -/
lemma isIso_extendRestrictScalarsAdj_unit_app_retractComplex :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} i).mapHomologicalComplex
      (ComplexShape.up ℤ)).unit.app (retractComplex ρ)) := by
  let η := ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} i).mapHomologicalComplex
    (ComplexShape.up ℤ)).unit.app (retractComplex ρ)
  have : ∀ n, IsIso (η.f n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      let j := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of B B))
      let j' := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((ModuleCat.restrictScalars.{u, u, u} m).obj (ModuleCat.of E E))
      let e := (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0).mapIso
        (extendRetractComplexIso hsq)
      have h : ∀ x, j'.hom (e.hom (η.f 0 x)) = g (j.hom x) := fun x ↦ by
        have hx : x = singleMk (show B from j.hom x) := (congrArg (fun q ↦ q x) j.hom_inv_id).symm
        have h₁ := extendRetractComplexIso_hom_f_mk hsq (j.hom x)
        rw [← hx] at h₁
        exact (congrArg j'.hom h₁).trans (congrArg (fun q ↦ q (show
          (ModuleCat.restrictScalars.{u, u, u} m).obj (ModuleCat.of E E) from g (j.hom x)))
            j'.inv_hom_id)
      refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
      have hj := (ConcreteCategory.isIso_iff_bijective j.hom).1 inferInstance
      have hj' := (ConcreteCategory.isIso_iff_bijective j'.hom).1 inferInstance
      have he := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
      refine ((hj'.comp he).of_comp_iff' _).1 ?_
      exact (congrArg Function.Bijective (funext h)).mpr (hg.comp hj)
    · have hX := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        ((ModuleCat.restrictScalars.{u, u, u} ρ).obj (ModuleCat.of B B)) n hn
      exact Limits.isIso_of_source_target_iso_zero _ hX.isoZero
        (((ModuleCat.restrictScalars.{u, u, u} i).map_isZero
          ((ModuleCat.extendScalars.{u, u, u} i).map_isZero hX)).isoZero)
  exact HomologicalComplex.Hom.isIso_of_components η

include hsq hg in
/-- **The unit at a ring.**  If `i : A → D` is flat and `D ⊗_A B = B`, the unit
`B ⟶ D ⊗ᴸ_A B` of derived extension and restriction of scalars along `i` is an isomorphism of
`D(A)`. -/
theorem isIso_unit_app_retractComplex (hi : i.Flat) :
    IsIso ((totalDerivedExtensionScalarsAdjunction i).unit.app
      (DerivedCategory.Q.obj (retractComplex ρ))) := by
  have h₁ := (totalDerivedExtensionScalars.{u, u, u} i).isIso_comparison_app_of_flat hi
    (retractComplex ρ)
  have h₂ := isIso_extendRestrictScalarsAdj_unit_app_retractComplex hsq hg
  refine (isIso_comp_right_iff _ ((ModuleCat.restrictScalars.{u, u, u} i).mapDerivedCategory.map
    ((totalDerivedExtensionScalars.{u, u, u} i).comparison.app (retractComplex ρ)))).1 ?_
  rw [totalDerivedExtensionScalarsAdjunction_unit_app_Q]
  exact IsIso.comp_isIso' (Functor.map_isIso _ _)
    ((ModuleCat.restrictScalars.{u, u, u} i).mapDerivedCategoryFactors.app _).isIso_inv

end CochainComplex.DerivedExtensionScalars
