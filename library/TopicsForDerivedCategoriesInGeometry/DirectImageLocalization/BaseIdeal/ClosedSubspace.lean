/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.BaseRingTensorModuleFlat
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MorphismKernelIdealShortExact
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardBaseScalars
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareStep
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ClosedImmersionPushforward
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSituation
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.CohomologyOnSites.Modules.UnitEndGlobalSmul
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
import Preliminaries.ModulesOnSites.Sheaf.SheafTensorUnitIsoLeftNaturality
import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposId
import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.Divisors.AssociatedPoints.Vanishing
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The cohomology of the structure sheaf of a closed subspace with acyclic ideal

Let `f : Y ⟶ Spec A` be a morphism of algebraic spaces such that `A ⟶ Γ(Y, 𝒪_Y)` is surjective and
`Hⁱ(Y, 𝒪_Y) = 0` for `i > 0`, and let `h : Z ⟶ Y` be a closed immersion whose ideal `I` satisfies
`Hⁱ(Y, I) = 0` for `i > 0`.  Then `A ⟶ Γ(Z, 𝒪_Z)` is surjective and `Hⁱ(Z, 𝒪_Z) = 0` for `i > 0`.

## Main results

* `DCAG.DirectImageLocalization.surjective_globalFunctionsOfMap_comp`
* `DCAG.DirectImageLocalization.subsingleton_structureObj_hom_shift`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Theorem 7.4.

## Tags

closed subspace, sheaf of ideals, global functions, vanishing of cohomology
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open DCAG.Cohomology.SiteModules

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
open DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y Z : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS}

/-- Let `h : Z ⟶ Y` be a closed immersion with ideal `I` and `H¹(Y, I) = 0`.  Every homomorphism
`𝒪_Y ⟶ h_*𝒪_Z` lifts to an endomorphism of `𝒪_Y`. -/
private theorem exists_comp_pushforwardStructureProjection_eq (h : Z ⟶ Y)
    (hh : IsClosedImmersion B S hS h.hom)
    (hK : Subsingleton (structureObj Y ⟶ ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj
        (kernelIdealSheaf B S hS h).toSheafOfModules)⟦(1 : ℤ)⟧))
    (a : SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶ (modulePushforward B S hS h).obj
      (SheafOfModules.unit (structureRingSheaf B S hS Z))) :
    ∃ t : SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶
      SheafOfModules.unit (structureRingSheaf B S hS Y),
      t ≫ pushforwardStructureProjection B S hS h = a := by
  have hT := (kernelIdealShortComplex_shortExact B S hS h hh).singleTriangle_distinguished
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₃ _ hT ((DerivedCategory.singleFunctor
    (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).map a) (hK.elim _ _)
  obtain ⟨t, rfl⟩ := (DerivedCategory.singleFunctor
    (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).map_surjective t
  exact ⟨t, (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).map_injective
    (((DerivedCategory.singleFunctor _ 0).map_comp _ _).trans ht.symm)⟩

/-- The rings of sections of the structure sheaf are commutative. -/
theorem isMulCommutative_structureRingSheaf (X : AlgebraicSpaces B S hS)
    (V : (SmallEtale B S hS X.1)ᵒᵖ) :
    IsMulCommutative ((structureRingSheaf B S hS X).obj.obj V) :=
  RingedSite.ringSheafSectionsIsMulCommutative (smallEtaleRingedSite B S hS X.1 X.2) V

attribute [local instance] isMulCommutative_structureRingSheaf

/-- The multiplication by a global function on `𝒪_Y`. -/
private noncomputable def mulUnit (s : GlobalFunctionRing (structureSheaf B S hS Y.1 Y.2)) :
    SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶
      SheafOfModules.unit (structureRingSheaf B S hS Y) :=
  globalSmul (structureRingSheaf B S hS Y) s (SheafOfModules.unit _)

/-- An endomorphism of `𝒪_Y` is the multiplication by a global function. -/
private theorem exists_eq_mulUnit (t : SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶
    SheafOfModules.unit (structureRingSheaf B S hS Y)) : ∃ s, t = mulUnit s :=
  ⟨_, eq_globalSmul_unitEndSection _ t⟩

/-- Two global functions with the same multiplication on `𝒪_Y` agree. -/
private theorem mulUnit_injective : Function.Injective (mulUnit (Y := Y)) := fun s s' h ↦
  (unitEndEquiv (structureRingSheaf B S hS Y)).injective
    ((unitEnd_eq_globalSmul (structureRingSheaf B S hS Y) s).trans
      (h.trans (unitEnd_eq_globalSmul (structureRingSheaf B S hS Y) s').symm))

/-- The map `𝒪_Y ⟶ h_*𝒪_Z` commutes with the multiplication by the elements of `A`. -/
private theorem mulUnit_comp_pushforwardStructureProjection (f : Y ⟶ schemeSpace U) (h : Z ⟶ Y)
    (x : Γ((toScheme B S hS).obj U, ⊤)) :
    mulUnit (globalFunctionsOfMap f x) ≫ pushforwardStructureProjection B S hS h =
      pushforwardStructureProjection B S hS h ≫ (modulePushforward B S hS h).map
        (mulUnit (globalFunctionsOfMap (h ≫ f) x)) :=
  (comp_globalSmul _ _ _).symm.trans (congrArg (pushforwardStructureProjection B S hS h ≫ ·)
    (modulePushforward_map_globalSmul_pullbackToGlobalFunctions B S hS h f _ x).symm)

/-- For a closed immersion `h`, an endomorphism of `𝒪_Z` is determined by the composite of
`𝒪_Y ⟶ h_*𝒪_Z` with its direct image. -/
private theorem eq_of_pushforwardStructureProjection_comp_eq (h : Z ⟶ Y)
    (hh : IsClosedImmersion B S hS h.hom)
    {a b : SheafOfModules.unit (structureRingSheaf B S hS Z) ⟶
      SheafOfModules.unit (structureRingSheaf B S hS Z)}
    (hab : pushforwardStructureProjection B S hS h ≫ (modulePushforward B S hS h).map a =
      pushforwardStructureProjection B S hS h ≫ (modulePushforward B S hS h).map b) : a = b := by
  have := epi_pushforwardStructureProjection B S hS h hh
  exact (fullyFaithfulModulePushforward B S hS h hh).map_injective
    ((cancel_epi (pushforwardStructureProjection B S hS h)).1 hab)

/-- Let `f : Y ⟶ Spec A` be a morphism with `A ⟶ Γ(Y, 𝒪_Y)` surjective, and let `h : Z ⟶ Y` be a
closed immersion such that every homomorphism `𝒪_Y ⟶ h_*𝒪_Z` lifts to an endomorphism of `𝒪_Y`.
Then `A ⟶ Γ(Z, 𝒪_Z)` is surjective. -/
private theorem surjective_globalFunctionsOfMap_comp_of_lift (f : Y ⟶ schemeSpace U)
    (hf : Function.Surjective (globalFunctionsOfMap f)) (h : Z ⟶ Y)
    (hh : IsClosedImmersion B S hS h.hom)
    (hl : ∀ a : SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶
      (modulePushforward B S hS h).obj (SheafOfModules.unit (structureRingSheaf B S hS Z)),
      ∃ t : SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶
        SheafOfModules.unit (structureRingSheaf B S hS Y),
        t ≫ pushforwardStructureProjection B S hS h = a) :
    Function.Surjective (globalFunctionsOfMap (h ≫ f)) := by
  intro y
  have hy := hl
    (pushforwardStructureProjection B S hS h ≫ (modulePushforward B S hS h).map (mulUnit y))
  exact hy.elim fun t ht ↦ (exists_eq_mulUnit t).elim fun s hs ↦ (hf s).elim fun x hx ↦
    ⟨x, mulUnit_injective (eq_of_pushforwardStructureProjection_comp_eq h hh
      ((mulUnit_comp_pushforwardStructureProjection f h x).symm.trans
        ((congrArg (· ≫ pushforwardStructureProjection B S hS h)
          ((congrArg mulUnit hx).trans hs.symm)).trans ht)))⟩

/-- Let `f : Y ⟶ Spec A` be a morphism with `A ⟶ Γ(Y, 𝒪_Y)` surjective, and let `h : Z ⟶ Y` be a
closed immersion with ideal `I` and `H¹(Y, I) = 0`.  Then `A ⟶ Γ(Z, 𝒪_Z)` is surjective. -/
theorem surjective_globalFunctionsOfMap_comp (f : Y ⟶ schemeSpace U)
    (hf : Function.Surjective (globalFunctionsOfMap f)) (h : Z ⟶ Y)
    (hh : IsClosedImmersion B S hS h.hom)
    (hK : Subsingleton (structureObj Y ⟶ ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj
        (kernelIdealSheaf B S hS h).toSheafOfModules)⟦(1 : ℤ)⟧)) :
    Function.Surjective (globalFunctionsOfMap (h ≫ f)) :=
  surjective_globalFunctionsOfMap_comp_of_lift f hf h hh
    (exists_comp_pushforwardStructureProjection_eq h hh hK)

/-- Let `h : Z ⟶ Y` be a closed immersion with ideal `I`, and let `i > 0` be such that
`Hⁱ(Y, 𝒪_Y) = 0` and `Hⁱ⁺¹(Y, I) = 0`.  Then `Hⁱ(Z, 𝒪_Z) = 0`. -/
theorem subsingleton_structureObj_hom_shift (h : Z ⟶ Y) (hh : IsClosedImmersion B S hS h.hom)
    (i : ℤ) (hY : Subsingleton (structureObj Y ⟶ (structureObj Y)⟦i⟧))
    (hK : Subsingleton (structureObj Y ⟶ ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj
        (kernelIdealSheaf B S hS h).toSheafOfModules)⟦i + 1⟧)) :
    Subsingleton (structureObj Z ⟶ (structureObj Z)⟦i⟧) := by
  have hT := Triangle.shift_distinguished _
    (kernelIdealShortComplex_shortExact B S hS h hh).singleTriangle_distinguished i
  have h₃ : Subsingleton (structureObj Y ⟶ ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj ((modulePushforward B S hS h).obj
        (SheafOfModules.unit (structureRingSheaf B S hS Z))))⟦i⟧) := by
    refine subsingleton_of_forall_eq 0 fun a ↦ ?_
    have h₀ : Subsingleton (structureObj Y ⟶ (((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj
          (kernelIdealSheaf B S hS h).toSheafOfModules)⟦i⟧)⟦(1 : ℤ)⟧) :=
      (((shiftFunctorAdd _ i 1).app _).homToEquiv).symm.subsingleton
    obtain ⟨t, rfl⟩ := Triangle.coyoneda_exact₃ _ hT a (h₀.elim _ _)
    exact (congrArg (· ≫ _) (hY.elim t 0)).trans zero_comp
  obtain ⟨e⟩ := nonempty_singleFunctor_comp_push_iso_of_isClosedImmersion h hh
  let e₁ : (push h).obj ((structureObj Z)⟦i⟧) ≅ ((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj ((modulePushforward B S hS h).obj
        (SheafOfModules.unit (structureRingSheaf B S hS Z))))⟦i⟧ :=
    ((push h).commShiftIso i).app (structureObj Z) ≪≫
      (shiftFunctor (D B S hS Y) i).mapIso (e.app _)
  exact ((pullStructureIso h).symm.homFromEquiv.trans
    (((pullPushAdj h).homEquiv _ _).trans e₁.homToEquiv)).subsingleton

end DCAG.DirectImageLocalization
