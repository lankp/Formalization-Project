/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeFppfDescentConverse

/-!
# The structure sheaf as a summand of a direct image

Let `g : U' ⟶ U` be a morphism of affine schemes such that `Γ(U')` is faithfully flat and finitely
presented as a module over `Γ(U)`.  Then `𝒪_U` is a direct summand of `g_*𝒪_{U'}`, for the small
étale sites of the algebraic spaces of `U` and `U'`.

## Main results

* `AlgebraicGeometry.Space.nonempty_retract_modulePushforward_structureModule`: as modules.
* `AlgebraicGeometry.Space.nonempty_retract_derivedModulePushforward_structureModule`: in the
  derived category, for `Rg_*𝒪_{U'}`.

## References

* [Stacks Project, Tag 058L](https://stacks.math.columbia.edu/tag/058L)

## Tags

faithfully flat, finite locally free, direct image, retract
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U' U : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)
  (hflat : letI := (representedAffineRingHom B S hS g).toAlgebra
    Module.FaithfullyFlat Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U', ⊤))
  (hfp : letI := (representedAffineRingHom B S hS g).toAlgebra
    Module.FinitePresentation Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U', ⊤))

include hflat hfp

/-- If `Γ(U')` is faithfully flat and finitely presented as a module over `Γ(U)`, then `𝒪_U` is a
direct summand of `g_*𝒪_{U'}`. -/
theorem nonempty_retract_modulePushforward_structureModule :
    Nonempty (Retract (structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
      ((modulePushforward B S hS (representedSpaceMap B S hS g)).obj
        (structureModule ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩))) := by
  let A := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let C := Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)
  let φ : A →+* C := representedAffineRingHom B S hS g
  let _ : Algebra A C := φ.toAlgebra
  have : Module.FaithfullyFlat A C := hflat
  have : Module.FinitePresentation A C := hfp
  have : Module.Projective A C := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := exists_linearMap_eq_one_of_faithfullyFlat (A := A) (B := C)
  let r : Retract (ModuleCat.of A A) ((ModuleCat.restrictScalars φ).obj (ModuleCat.of C C)) :=
    { i := ModuleCat.ofHom (Algebra.linearMap A C)
      r := ModuleCat.ofHom (X := C) (Y := A) s
      retract := ModuleCat.hom_ext (LinearMap.ext_ring (by
        change s (algebraMap A C 1) = 1
        rw [map_one, hs])) }
  exact ⟨((Retract.ofIso (representedAffineAssociatedObjUnitIso B S hS U).symm).trans
    (r.map (representedAffineAssociated B S hS U))).trans (Retract.ofIso
      (((representedAffineAssociatedModulePushforwardIso B S hS g).app (ModuleCat.of C C)).symm ≪≫
        (modulePushforward B S hS (representedSpaceMap B S hS g)).mapIso
          (representedAffineAssociatedObjUnitIso B S hS U')))⟩

/-- If `Γ(U')` is faithfully flat and finitely presented as a module over `Γ(U)`, then `𝒪_U` is a
direct summand of `Rg_*𝒪_{U'}` in `D(𝒪_U)`. -/
theorem nonempty_retract_derivedModulePushforward_structureModule :
    Nonempty (Retract
      ((DerivedCategory.singleFunctor _ 0).obj
        (structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩))
      ((derivedModulePushforward B S hS (representedSpaceMap B S hS g)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (structureModule ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩)))) := by
  obtain ⟨r⟩ := nonempty_retract_modulePushforward_structureModule B S hS g hflat hfp
  exact ⟨(r.map (DerivedCategory.singleFunctor _ 0)).trans (Retract.ofIso
    (derivedModulePushforwardStructureModuleIso B S hS _ (isAffineHom_of_isAffineSpace B S hS _
      (isAffineSpace_yoneda B S hS U' inferInstance)
      (isAffineSpace_yoneda B S hS U inferInstance))).symm)⟩

end AlgebraicGeometry.Space
