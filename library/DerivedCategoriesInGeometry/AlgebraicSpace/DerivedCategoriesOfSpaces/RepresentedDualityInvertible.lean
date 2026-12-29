/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleOnAffineScheme
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedQuasicoherentDerivedSquare
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidalInstanceIndependence

/-!
# Invertible objects and the equivalence of Stacks 071Q

For an affine scheme `T` with associated algebraic space `h_T`, an object of `D_QCoh(𝒪_T)` is
invertible if and only if the corresponding object of `D_QCoh(𝒪_{h_T})` is.

## Main results

* `AlgebraicGeometry.Space.isInvertible_representedDualityEquivalence_obj_iff`: for an affine
  scheme `T`, the equivalence `D_QCoh(𝒪_T) ≌ D_QCoh(𝒪_{h_T})` preserves and reflects invertibility.

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

/-- The equivalence `D_QCoh(𝒪_T) ≌ D_QCoh(𝒪_{h_T})` of [Stacks, Tag 071Q] is given on objects by the
pullback `ε^*` to the small étale site. -/
def representedDualityObjIso (T : BigFppfOver B S hS)
    (M : @DCAG.Duality.quasiCoherentDerivedCategory
      (representedSchemeRepresentedZariskiRingedToposHom B S hS T)
      (Scheme.Modules.hasDerivedCategory _)) :
    ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj ≅
      (representedDerivedAssociatedModule B S hS T).obj
        ((DCAG.DerivedModel.schemeModulesComparison
          (representedSchemeRepresentedZariskiRingedToposHom B S hS T)).inverse.obj M.obj) :=
  let F : ((BigFppfOver.toScheme B S hS).obj T).Modules ⥤
      Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) :=
    representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T
  haveI : F.Additive := additive_representedZariskiModulePullback B S hS T
  haveI : PreservesFiniteLimits F := preservesFiniteLimits_representedZariskiModulePullback B S hS T
  haveI : PreservesFiniteColimits F :=
    preservesFiniteColimits_representedZariskiModulePullback B S hS T
  let φ : F.mapDerivedCategory ≅ representedDerivedAssociatedModule B S hS T :=
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso F
      (representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T))
      (representedZariskiModulePullbackAssociatedModuleIsoRepresentedZariskiModuleAdjunction
        B S hS T)
  (representedQuasicoherentDerivedEquivalenceFunctorCompιIso T).app M ≪≫
    (representedZariskiDerivedPullbackIso B S hS T).app _ ≪≫ φ.app _

/-- Let `T` be affine and `M ∈ D_QCoh(𝒪_T)`.  The object of `D_QCoh(𝒪_{h_T})` corresponding to `M`
([Stacks, Tag 071Q]) is invertible if and only if `M` is. -/
theorem isInvertible_representedDualityEquivalence_obj_iff (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (M : @DCAG.Duality.quasiCoherentDerivedCategory
      (representedSchemeRepresentedZariskiRingedToposHom B S hS T)
      (Scheme.Modules.hasDerivedCategory _)) :
    (letI := (smallEtaleDerivedTensorProduct B S hS
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).monoidal;
    IsInvertible (C := DerivedModules B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
      ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj) ↔
    @IsInvertible _ _ (@Scheme.Modules.derivedMonoidal ((BigFppfOver.toScheme B S hS).obj T)
      (Scheme.Modules.hasDerivedCategory _)) M.obj := by
  let _ := (smallEtaleDerivedTensorProduct B S hS
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).monoidal
  refine Iff.trans ⟨isInvertible_of_iso (representedDualityObjIso T M),
    isInvertible_of_iso (representedDualityObjIso T M).symm⟩ ?_
  let N := (DCAG.Duality.quasiCoherentDerivedCategoryModelEquiv
    (representedSchemeRepresentedZariskiRingedToposHom B S hS T)).inverse.obj M
  refine (isInvertible_representedDerivedAssociatedModule_obj_iff T N.obj N.property).trans ?_
  let := Scheme.Modules.hasDerivedCategory ((BigFppfOver.toScheme B S hS).obj T)
  exact Scheme.Modules.isInvertible_standard_iff ((BigFppfOver.toScheme B S hS).obj T) M.obj

end AlgebraicGeometry.Space
