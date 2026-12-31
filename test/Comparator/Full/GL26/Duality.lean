/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
import TopicsForDerivedCategoriesInGeometry.Perfectness.Defs
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TriangulatedCategories.WeakApproximability.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedClassicalGenerator
import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmodulePushforward
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedQuasicoherentDerived
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import SchemeTheory.Varieties.Curve.Defs
import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
import TopicsForDerivedCategoriesInGeometry.Duality.ClosedImage
import TopicsForDerivedCategoriesInGeometry.Duality.FlatBoundedBaseChange
import TopicsForDerivedCategoriesInGeometry.Duality.FlatPerfectBaseChange
import TopicsForDerivedCategoriesInGeometry.Duality.Nagata
import TopicsForDerivedCategoriesInGeometry.Duality.ProperShriek
import TopicsForDerivedCategoriesInGeometry.Duality.RhoComposite
import TopicsForDerivedCategoriesInGeometry.Duality.RhoProper
import TopicsForDerivedCategoriesInGeometry.Duality.Sigma
import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.RhoFiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ShriekFiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.SigmaFiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimensionComparison

/-!
# The solution of the third-tier comparator for [GL26]: duality

The statements of `preprints/Full/GL26.lean` on the functors `f^×` and `f^!`, proved from the
library's tagged theorems.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect
open DCAG.Duality (RhoData)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.21**, by `DCAG.Duality.isIso_rho_app_of_hasFiniteTorDimension`,
`isIso_rho_app_of_isProper`, `isIso_rho_app_of_isProper_comp` and `isIso_rho_app_of_dplusQc`. -/
theorem lem_neeman186 {X Y Z : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X)
    (hZN : IsNoetherianSpace Z) (hYN : IsNoetherianSpace Y) (hXN : IsNoetherianSpace X)
    (hfs : IsSeparated B S hS f.hom) (hf : IsFinitePresentation B S hS f.hom)
    (hgs : IsSeparated B S hS g.hom) (hg : IsFinitePresentation B S hS g.hom) :
    Nonempty (RhoData f g) ∧ ∀ D : RhoData f g,
      ∃ hi : IsQcqsHom D.i,
        (∃! e : upperTimes D.i hi ≅ pullQc D.i, ∀ G,
          (pullPushAdj D.i).counit.app ((upperTimes D.i hi).obj G).obj ≫ (e.hom.app G).hom =
            (pull D.i).map ((upperTimesAdj D.i hi).counit.app G).hom) ∧
        ∀ e : upperTimes D.i hi ≅ pullQc D.i,
          (∀ G, (pullPushAdj D.i).counit.app ((upperTimes D.i hi).obj G).obj ≫ (e.hom.app G).hom =
            (pull D.i).map ((upperTimesAdj D.i hi).counit.app G).hom) →
          (HasGlobalFiniteTorDimension f → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            (IsProperHom g → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            (IsProperHom (f ≫ g) → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            ∀ E, DplusQc X E.obj → IsIso ((rhoOfIso D hXN hYN hi e).app E) := by
  have hf' : IsNoethSepFpHom f := ⟨hZN, hYN, hfs, hf⟩
  refine ⟨DCAG.Duality.nonempty_rhoData_of_isNoethSepFpHom hf' ⟨hYN, hXN, hgs, hg⟩,
    fun D ↦ ?_⟩
  have hF := D.facts hXN hYN
  have hi := DCAG.Duality.isQcqsHom_of_qcqs D.i hF.1.1 hF.1.2.1 hF.2.2.2.1.2.1
  refine ⟨hi, ⟨upperTimesIsoPullQc D.i hi hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2,
    counit_app_comp_upperTimesIsoPullQc_hom_app D.i hi _ _,
    eq_upperTimesIsoPullQc D.i hi _ _⟩, fun e he ↦ ?_⟩
  obtain rfl := eq_upperTimesIsoPullQc D.i hi hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 e he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    DCAG.Duality.isIso_rho_app_of_dplusQc D hXN hYN⟩
  · have := DCAG.Duality.isIso_rho_app_of_hasFiniteTorDimension D hXN hYN
      (h.hasFiniteTorDimension hYN.1 hYN.2.1 hZN.1 hZN.2.1)
    exact NatIso.isIso_of_isIso_app (DCAG.Duality.rho D hXN hYN)
  · have := DCAG.Duality.isIso_rho_app_of_isProper D hXN hYN h
    exact NatIso.isIso_of_isIso_app (DCAG.Duality.rho D hXN hYN)
  · have := DCAG.Duality.isIso_rho_app_of_isProper_comp D hXN hYN h
    exact NatIso.isIso_of_isIso_app (DCAG.Duality.rho D hXN hYN)

/-- **Lemma 2.22**, by `DCAG.Duality.upperTimesIsoUpperShriek`. -/
theorem lem_neeman187 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hX : IsNoetherianSpace X) (hfp : IsProperHom f)
    (c : DCAG.Duality.Compactification f) :
    Nonempty (upperTimes f hf ≅ upperShriek c hX.1 hX.2.1) :=
  ⟨upperTimesIsoUpperShriek hf hfp c hX.1⟩

/-- **Lemma 2.23**, by
`DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`,
`isIso_shriekBaseChange_app_of_isFlat`,
`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension` and
`isIso_upperTimesBaseChange_app_of_isFlat`. -/
theorem lem_neeman188 {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
    {v : Y ⟶ Z} (sq : IsPullback u f g v) (hWN : IsNoetherianSpace W)
    (hXN : IsNoetherianSpace X) (hYN : IsNoetherianSpace Y) (hZN : IsNoetherianSpace Z)
    (hv : IsFlatHom v) :
    (IsFlatHom u →
      IsSeparated B S hS u.hom → IsFinitePresentation B S hS u.hom →
      IsSeparated B S hS f.hom → IsFinitePresentation B S hS f.hom →
      IsSeparated B S hS g.hom → IsFinitePresentation B S hS g.hom →
      IsSeparated B S hS v.hom → IsFinitePresentation B S hS v.hom →
      ∀ c : DCAG.Duality.Compactification g,
        (HasGlobalFiniteTorDimension f → IsIso (shriekBaseChange sq c hZN hYN hv)) ∧
          ∀ E, DplusQc Z E.obj → IsIso ((shriekBaseChange sq c hZN hYN hv).app E)) ∧
      (IsProperHom g → ∀ hg : IsQcqsHom g,
        (HasGlobalFiniteTorDimension f → IsIso (upperTimesBaseChange sq hg hYN.1 hYN.2.1 hv)) ∧
          ∀ E, DplusQc Z E.obj → IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hv).app E)) := by
  refine ⟨fun hu hus hufp hfs hffp hgs hgfp hvs hvfp c ↦ ⟨fun h ↦ ?_,
    DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat sq c hZN hYN hv⟩,
    fun hgp hg ↦
    ⟨fun h ↦ ?_, DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat sq hg hgp hXN
      hZN hYN hv⟩⟩
  · have := DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension
      sq c hZN hYN hv (h.hasFiniteTorDimension hYN.1 hYN.2.1 hWN.1 hWN.2.1)
    exact NatIso.isIso_of_isIso_app _
  · have := DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension
      sq hg hgp hXN hZN hYN hv
      (h.hasFiniteTorDimension hYN.1 hYN.2.1 hWN.1 hWN.2.1)
    exact NatIso.isIso_of_isIso_app _

/-- **Lemma 2.24**, by `DCAG.Duality.isIso_chi_of_perf`, `isIso_sigma_of_perf`
and `isIso_sigma_of_hasFiniteTorDimension`. -/
theorem lem_neeman189 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f) :
    (∀ E G, Perf X E.obj → IsIso ((chiNat f hf).app (E, G))) ∧
      ((hYN : IsNoetherianSpace Y) → (hXN : IsNoetherianSpace X) →
        IsSeparated B S hS f.hom → IsFinitePresentation B S hS f.hom →
          ∀ c : DCAG.Duality.Compactification f,
          (∀ E G, Perf X E.obj → IsIso ((sigmaNat c hXN.1 hXN.2.1).app (E, G))) ∧
            (HasGlobalFiniteTorDimension f → IsIso (sigmaNat c hXN.1 hXN.2.1))) := by
  refine ⟨fun E G hE ↦ DCAG.Duality.isIso_chi_of_perf f hf E G hE,
    fun hYN hXN hs hfp c ↦
      ⟨fun E G hE ↦ DCAG.Duality.isIso_sigma_of_perf c hXN.1 hXN.2.1 E G hE, fun h ↦ ?_⟩⟩
  have hf' : IsNoethSepFpHom f := ⟨hYN, hXN, hs, hfp⟩
  obtain rfl : hXN = hf'.noetherian_target := rfl
  have (P : (Dqc X).FullSubcategory × (Dqc X).FullSubcategory) :
      IsIso ((sigmaNat c hf'.noetherian_target.1 hf'.noetherian_target.2.1).app P) := by
    obtain ⟨E, G⟩ := P
    exact DCAG.Duality.isIso_sigma_of_hasFiniteTorDimension hf'
      (h.hasFiniteTorDimension hf'.noetherian_target.1 hf'.noetherian_target.2.1 hYN.1 hYN.2.1)
      c E G
  exact NatIso.isIso_of_isIso_app _

end

end GL26
