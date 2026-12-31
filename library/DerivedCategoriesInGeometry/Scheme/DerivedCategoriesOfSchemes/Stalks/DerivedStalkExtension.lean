/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkSpecialization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ExtensionLocalization
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkSpecializationLocalization
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyCompare
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyNaturality

/-!
# Stalks at a generalization as derived localizations

Let `x` be a generalization of a point `y` of a scheme `X`.  For `K` in `D(𝒪_X)` there is a natural
morphism `K_y ⊗ᴸ 𝒪_{X,x} → K_x` in `D(𝒪_{X,x})`.  It is an isomorphism if `K` has quasi-coherent
cohomology: the stalk at `x` is the localization of the stalk at `y`.

## Main definitions

* `AlgebraicGeometry.Scheme.derivedStalkExtension`: the natural morphism.

## Main results

* `AlgebraicGeometry.Scheme.homologyMap_derivedStalkExtension_extendClass`: on cohomology it extends
  the specialization of stalks.
* `AlgebraicGeometry.Scheme.isIso_derivedStalkExtension_app`: it is an isomorphism for
  quasi-coherent cohomology.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)

## Tags

derived category, stalk, specialization, localization
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory RingTheory.TorProducts CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor)
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {x y : X} (h : x ⤳ y)

/-- The specialization `M_y → M_x` of the stalks of modules as a natural transformation. -/
def stalkSpecializationNatTrans : modulesStalkFunctor X y ⟶ modulesStalkFunctor X x ⋙
    ModuleCat.restrictScalars.{u, u, u} (X.presheaf.stalkSpecializes h).hom where
  app M := ModuleCat.semilinearMapAddEquiv _ _ _ (M.stalkSpecialization h)
  naturality M N f := by
    ext m
    exact Modules.stalkSpecialization_map h f m

/-- The natural morphism `K_y → K_x` in `D(𝒪_{X,y})`. -/
def derivedStalkSpecializationNatTrans : derivedStalkFunctor y ⟶ derivedStalkFunctor x ⋙
    (ModuleCat.restrictScalars.{u, u, u} (X.presheaf.stalkSpecializes h).hom).mapDerivedCategory :=
  (stalkSpecializationNatTrans h).mapDerivedCategory ≫
    (Functor.mapDerivedCategoryCompIso _ _).inv

/-- The natural morphism `K_y ⊗ᴸ 𝒪_{X,x} → K_x` in `D(𝒪_{X,x})` for a generalization `x` of `y`. -/
def derivedStalkExtension : derivedStalkFunctor y ⋙
    (totalDerivedExtensionScalars.{u, u, u} (X.presheaf.stalkSpecializes h).hom).functor ⟶
      derivedStalkFunctor x :=
  Functor.whiskerRight (derivedStalkSpecializationNatTrans h) _ ≫
    Functor.whiskerLeft (derivedStalkFunctor x)
      (totalDerivedExtensionScalarsAdjunction (X.presheaf.stalkSpecializes h).hom).counit

/-- The morphism `K_y → K_x` is the specialization of stalks on the cohomology sheaves. -/
theorem homologyMap_derivedStalkSpecializationNatTrans (K : DerivedCategory X.Modules) (n : ℤ)
    (e : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj K)) :
    ((ModuleCat.restrictScalars.{u, u, u}
        (X.presheaf.stalkSpecializes h).hom).mapDerivedCategoryHomologyFunctorIso n).hom.app _
        ((homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).map
          ((derivedStalkSpecializationNatTrans h).app K) e) =
      derivedStalkSpecialization h K n e := by
  let r := ModuleCat.restrictScalars.{u, u, u} (X.presheaf.stalkSpecializes h).hom
  let S := modulesStalkFunctor X x
  have h₁ := NatTrans.homologyMap_mapDerivedCategory_app (stalkSpecializationNatTrans h) n K
  have h₂ := Functor.homologyMap_mapDerivedCategoryCompIso_hom_app S r n K
  have h₃ : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).map
        ((derivedStalkSpecializationNatTrans h).app K) ≫
      (r.mapDerivedCategoryHomologyFunctorIso n).hom.app _ ≫
        r.map ((S.mapDerivedCategoryHomologyFunctorIso n).hom.app K) =
      ((modulesStalkFunctor X y).mapDerivedCategoryHomologyFunctorIso n).hom.app K ≫
        (stalkSpecializationNatTrans h).app _ := by
    have h₀ : (derivedStalkSpecializationNatTrans h).app K ≫
        (Functor.mapDerivedCategoryCompIso S r).hom.app K =
          (stalkSpecializationNatTrans h).mapDerivedCategory.app K :=
      congr($((Iso.eq_comp_inv _).mp
        (show derivedStalkSpecializationNatTrans h = _ from rfl)).app K)
    exact congr(_ ≫ $h₂.symm).trans ((Functor.map_comp_assoc _ _ _ _).symm.trans
      (congr((homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).map $h₀ ≫ _).trans h₁))
  rw [derivedStalkSpecialization,
    S.mapDerivedCategoryHomologyIso_eq_mapDerivedCategoryHomologyFunctorIso,
    Functor.mapDerivedCategoryHomologyIso_eq_mapDerivedCategoryHomologyFunctorIso]
  refine (((S.mapDerivedCategoryHomologyFunctorIso n).app K).toLinearEquiv.eq_symm_apply).mpr ?_
  exact congr($h₃ e)

/-- On cohomology the morphism `K_y ⊗ᴸ 𝒪_{X,x} → K_x` sends `e ⊗ 1` to the specialization
of `e`. -/
theorem homologyMap_derivedStalkExtension_extendClass (K : DerivedCategory X.Modules) (n : ℤ)
    (e : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj K)) :
    (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n).map ((derivedStalkExtension h).app K)
        (extendClass (X.presheaf.stalkSpecializes h).hom _ n e) =
      derivedStalkSpecialization h K n e := by
  rw [map_extendClass, ← homologyMap_derivedStalkSpecializationNatTrans]
  have h₁ : (totalDerivedExtensionScalarsAdjunction (X.presheaf.stalkSpecializes h).hom).homEquiv
      _ _ ((derivedStalkExtension h).app K) = (derivedStalkSpecializationNatTrans h).app K :=
    ((totalDerivedExtensionScalarsAdjunction _).homEquiv_apply_eq _ _).mpr
      ((totalDerivedExtensionScalarsAdjunction _).homEquiv_counit _ _ _).symm
  rw [h₁]

/-- **Stalks at a generalization are localizations** ([Stacks, Tag 06Z0]): if `K` has quasi-coherent
cohomology, then `K_y ⊗ᴸ 𝒪_{X,x} → K_x` is an isomorphism. -/
theorem isIso_derivedStalkExtension_app (K : DerivedCategory X.Modules)
    (hK : ∀ i, ((homologyFunctor X.Modules i).obj K).IsQuasicoherent) :
    IsIso ((derivedStalkExtension h).app K) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := DCAG.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  let S := ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)).primeCompl
  have hS (s : S) : IsUnit (X.presheaf.stalkSpecializes h s) := not_not.mp s.2
  refine (DerivedCategory.isIso_iff _ _).mpr fun n ↦ (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have := hK n
  let σ := (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n).map
    ((derivedStalkExtension h).app K)
  refine ⟨(injective_iff_map_eq_zero σ.hom).mpr fun w hw ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨s, a, ha⟩ := exists_smul_eq_extendClass S ((derivedStalkFunctor y).obj K) n w
    have ha' : derivedStalkSpecialization h K n a = 0 := by
      rw [← homologyMap_derivedStalkExtension_extendClass]
      exact (congrArg σ ha.symm).trans ((map_smul σ.hom _ w).trans (by rw [hw, smul_zero]))
    obtain ⟨r, hr, hr'⟩ := exists_smul_eq_zero_of_derivedStalkSpecialization_eq_zero h ha'
    refine ((hS s).smul_eq_zero).mp (ha.trans ((hr.smul_eq_zero).mp ?_))
    rw [← map_smulₛₗ, hr', map_zero]
  · obtain ⟨r, a, ⟨v, hv⟩, ha⟩ := exists_derivedStalkSpecialization_eq_smul h b
    refine ⟨(↑v⁻¹ : X.presheaf.stalk x) • extendClass (X.presheaf.stalkSpecializes h).hom _ n a, ?_⟩
    refine (map_smul σ.hom _ _).trans ?_
    rw [homologyMap_derivedStalkExtension_extendClass, ha, ← hv, smul_smul, Units.inv_mul, one_smul]

end AlgebraicGeometry.Scheme
