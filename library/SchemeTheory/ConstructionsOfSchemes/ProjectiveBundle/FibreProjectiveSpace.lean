/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/FibreProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Categories.Adjunction.CounitHomExt
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import Preliminaries.Categories.Limits.CoproductOffDiagonal
public import Preliminaries.Categories.Limits.FunctorCategory.ShortExactColimit
public import Preliminaries.Categories.Localization.MapHomotopyCategoryAdjunctionCounit
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.InjectiveQuasiIso
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestrictionNaturality
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonBraiding
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMapUnderived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangePasting
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSingleTensorIso
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorShiftCancel
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.IdempotentSplitting
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalStalk
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import Preliminaries.CohomologyOfSheaves.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.RestrictedPushforwardComposite
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShiftCompatibility
public import Preliminaries.CohomologyOnSites.TensorComplex.AssociatorSections
public import Preliminaries.CohomologyOnSites.TensorComplex.UnitLeftFactorCollapse
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.CommutativeAlgebra.Blowup.SecondCentreFactorization
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.CommutativeAlgebra.ExteriorPower.WedgeFiltration
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedSquareCommShift
public import Preliminaries.DerivedCategories.DerivedCategory.ExactCompositionComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyFactorsh
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.DerivedCategory.StandardModelScoped
public import Preliminaries.DerivedCategories.DerivedCategory.StupidTruncationTriangle
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.KGroup.Ring
public import Preliminaries.DerivedCategories.LocalizingAdmissible
public import Preliminaries.DerivedCategories.MapBifunctorHomotopyEquiv
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray
public import Preliminaries.DerivedCategories.StupidTruncationLE
public import Preliminaries.DerivedCategories.TotalComplexQuasiIsoShift
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraMonoidalAdjunction
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRegularModule
public import Preliminaries.HomologicalAlgebra.Transport
public import Preliminaries.ModulesOnSites.Constructions.DirectSumQuasiCompactSections
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimits
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.IsIsoLocalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraiding
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsCoextension
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorLimit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCoherence
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Composite
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.SingleDegreeUnit
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.SheavesOfModules.Flat.PullbackTensorExact
public import Preliminaries.SheavesOfModules.PicardGroup.PullbackHom
public import Preliminaries.SheavesOfModules.ProjectionFormula.BaseChangeSquare
public import Preliminaries.SheavesOfModules.StalkRestrictScalars
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SectionsAndStalks
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve
public import Preliminaries.SitesAndSheaves.Point.OpensConservativeFamily
public import Preliminaries.SitesAndSheaves.Point.OpensPointModuleFiberStalk
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.Bundle
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperSupport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Support.SchemeTheoreticCoherent
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.FiniteFibres
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import SchemeTheory.ConstructionsOfSchemes.FPAlgebraSheaf.Locality
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.KoszulContractionStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.TensorProduct
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChange
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.DeRhamCohomology.DeRham.ProjectiveSpaceTwist
public import SchemeTheory.DeRhamCohomology.RegularSequence.GlobalSmulCenter
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.Divisors.AffineBlowupCharts
public import SchemeTheory.Divisors.ChartSectionRing
public import SchemeTheory.Divisors.MorphismAssociatedPoints.Flat
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.Divisors.Transform.StandardChart
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.ChartRestrictScalars
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.TorDimensionOpenBase
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairDerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExteriorPowerOne
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic
public import SchemeTheory.PropertiesOfSchemes.TildeFlat
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.Varieties.ProjectiveBundle.LocallyFreeSmooth
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SourceChernSetup
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibres of a projective bundle

Let `ℰ` be a finite locally free module of rank `n + 1` on a scheme `X`. The fibre over a point `y`
of the projective bundle `𝐏(ℰ)` is the projective space of dimension `n` over the residue field of
`y`, and `𝒪(1)` restricts to `𝒪(1)`.

## Main results

* `DCAG.ProjectiveBundleFibre.exists_iso_freeProjectiveBundle`,
  `DCAG.ProjectiveBundleFibre.exists_iso_projectiveBundle_free`: the projective bundle of a free
  module on `Spec A`.
* `DCAG.ProjectiveBundleFibre.smooth_projectiveBundleToBase`,
  `DCAG.ProjectiveBundleFibre.isProper_projectiveBundleToBase_of_rank`: the projection `𝐏(ℰ) ⟶ X` is
  smooth and proper.
* `DCAG.ProjectiveBundleFibre.exists_isPullback_projectiveBundle`: the fibres.

## References

* [Stacks Project, Tag 0FMT](https://stacks.math.columbia.edu/tag/0FMT)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.RelativeProj (projectiveBundle projectiveBundleToBase tautologicalDatumTwist
  isInvertible_tautologicalDatumTwist)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveBundleFibre

open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DCAG.SheafOfModules (pullbackPicardHom)

/-- The two morphisms from projective space to `Spec A` are equal. -/
theorem projToSpecCoeff_eq_projModelToSpec (A : Type u) [CommRing A] (n : ℕ) :
    projToSpecCoeff A n = DCAG.ProjectiveCohomology.projModelToSpec A n := by
  unfold projToSpecCoeff DCAG.ProjectiveCohomology.projModelToSpec
    DCAG.ProjectiveCohomology.polyDegreeZeroHom
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  change GradedRing.projZeroRingHom' _ (algebraMap A (MvPolynomial (Fin (n + 1)) A) r) =
    (DCAG.ProjectiveChart.degreeZeroEquiv A n).symm r
  rw [← SetLike.GradeZero.coe_algebraMap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) r,
    GradedRing.projZeroRingHom'_apply_coe]
  apply Subtype.ext
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq,
    DCAG.ProjectiveChart.coe_eq_C_degreeZeroEquiv, RingEquiv.apply_symm_apply]

/-- The inverse image of the class of an invertible module in the Picard group is the class of the
inverse image. -/
theorem pullbackPicardHom_picardClassOf {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    pullbackPicardHom f (DCAG.WeilCohomology.picardClassOf Y L hL) =
      DCAG.WeilCohomology.picardClassOf X ((Scheme.Modules.pullback f).obj L)
        (DCAG.RelativeProj.isInvertible_pullback_obj f L hL) :=
  DCAG.SheafOfModules.pullbackPicardHom_picardClass f L _

/-- For `g ∘ f = h` the isomorphism `f^*(g^*E) ≅ h^*E`. -/
private def pullbackPullbackIsoOfComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (hfg : f ≫ g = h) (E : Z.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj E) ≅
      (Scheme.Modules.pullback h).obj E :=
  (Scheme.Modules.pullbackComp f g).app E ≪≫ (Scheme.Modules.pullbackCongr hfg).app E

/-- Let `E` be free on an open `U`. The inverse image of `E` under a morphism with image in `U` is
free. -/
theorem nonempty_iso_pullback_of_restrict_free {X T : Scheme.{u}} (E : X.Modules) (I : Type u)
    (U : X.Opens) (e : E.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I)
    (j : T ⟶ X) (hj : Set.range j ⊆ U) :
    Nonempty (SheafOfModules.free (R := T.ringCatSheaf) I ≅ (Scheme.Modules.pullback j).obj E) := by
  have hj' : Set.range j ⊆ Set.range U.ι := by rwa [U.range_ι]
  let j' : T ⟶ U.toScheme := IsOpenImmersion.lift U.ι j hj'
  have hfac : j' ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  exact ⟨(Scheme.Modules.pullbackFreeIso j' I).symm ≪≫ (Scheme.Modules.pullback j').mapIso e.symm ≪≫
    (Scheme.Modules.pullback j').mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E) ≪≫
    pullbackPullbackIsoOfComp j' U.ι hfac E⟩

variable (A : Type u) [CommRing A] (n : ℕ)

/-- The projective space of dimension `n` over `A` is isomorphic over `Spec A` to the projective
bundle of the free module of rank `n + 1`, and the isomorphism is compatible with `𝒪(1)`. -/
theorem exists_iso_freeProjectiveBundle :
    ∃ θ : AlgebraicGeometry.Proj (DCAG.AlgebraicGeometry.ProjPolyChart.polyGrading A n) ≅
        (DCAG.SymGraded.freeProjectiveBundle (X := Spec (CommRingCat.of A)) n).scheme,
      θ.hom ≫ (DCAG.SymGraded.freeProjectiveBundle (X := Spec (CommRingCat.of A)) n).toBase =
          projToSpecCoeff A n ∧
        Nonempty ((Scheme.Modules.pullback θ.hom).obj
            (DCAG.ProjectiveBundleSplitting.tautologicalTwist
              (DCAG.SymGraded.freeModule (X := Spec (CommRingCat.of A))
                (DCAG.SymGraded.coordIndex.{u} n))
              (DCAG.SymGraded.isQuasicoherentPieces_free (X := Spec (CommRingCat.of A))
                (DCAG.SymGraded.coordIndex.{u} n))) ≅
          DCAG.ProjectiveBundleDeRham.projectiveTwistOne A n) := by
  have sq1 := DCAG.ProjectiveCohomology.isPullback_terminal_from_projModel A n
  have sq2 := DCAG.Chow.FreeTower.isPullback_projectiveBundleToIntegralModel
    (Spec (CommRingCat.of A)) n
  let θ := sq1.isoIsPullback _ _ sq2.flip
  have hfst :
      θ.hom ≫ (DCAG.SymGraded.freeProjectiveBundle (X := Spec (CommRingCat.of A)) n).toBase =
      DCAG.ProjectiveCohomology.projModelToSpec A n := sq1.isoIsPullback_hom_fst _ _ sq2.flip
  have hsnd :
      θ.hom ≫ DCAG.SymGraded.projectiveBundleToIntegralModel (X := Spec (CommRingCat.of A)) n =
      DCAG.ProjectiveCohomology.projModelMap n
        (DCAG.AlgebraicGeometry.ProjPolyChart.integralCoeffHom A) :=
    sq1.isoIsPullback_hom_snd _ _ sq2.flip
  obtain ⟨β, -⟩ := DCAG.Chow.FreeTower.exists_tautologicalTwist_iso_pullback
    (Spec (CommRingCat.of A)) n
  obtain ⟨γ⟩ := DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport A n 1
  exact ⟨θ, hfst.trans (projToSpecCoeff_eq_projModelToSpec A n).symm,
    ⟨(Scheme.Modules.pullback θ.hom).mapIso β ≪≫ pullbackPullbackIsoOfComp _ _ hsnd _ ≪≫ γ⟩⟩

/-- The projective space of dimension `n` over `A` is isomorphic over `Spec A` to `ℙ(𝒪^{n+1})`, and
the isomorphism is compatible with `𝒪(1)`. -/
theorem exists_iso_projectiveBundle_free :
    haveI : (SheafOfModules.free (R := (Spec (CommRingCat.of A)).ringCatSheaf)
        (ULift.{u} (Fin (n + 1)))).IsQuasicoherent := inferInstance
    ∃ ψ : AlgebraicGeometry.Proj (DCAG.AlgebraicGeometry.ProjPolyChart.polyGrading A n) ≅
        projectiveBundle (Spec (CommRingCat.of A)) (SheafOfModules.free (ULift.{u} (Fin (n + 1)))),
      ψ.hom ≫ projectiveBundleToBase _ _ = projToSpecCoeff A n ∧
        Nonempty ((Scheme.Modules.pullback ψ.hom).obj (tautologicalDatumTwist _) ≅
          DCAG.ProjectiveBundleDeRham.projectiveTwistOne A n) := by
  have : (SheafOfModules.free (R := (Spec (CommRingCat.of A)).ringCatSheaf)
        (ULift.{u} (Fin (n + 1)))).IsQuasicoherent := inferInstance
  obtain ⟨θ, hθ, ⟨τ⟩⟩ := exists_iso_freeProjectiveBundle A n
  let F := SheafOfModules.free (R := (Spec (CommRingCat.of A)).ringCatSheaf)
    (ULift.{u} (Fin (n + 1)))
  have h : (θ ≪≫ DCAG.RelativeProj.bundlePresentationIso F).hom ≫
      (DCAG.RelativeProj.bundlePresentationIso F).inv = θ.hom := by simp
  exact ⟨θ ≪≫ DCAG.RelativeProj.bundlePresentationIso F,
    (Category.assoc _ _ _).trans ((congrArg (fun k ↦ θ.hom ≫ k)
      (DCAG.RelativeProj.bundlePresentationIso_hom_comp_toBase F)).trans hθ),
    ⟨pullbackPullbackIsoOfComp _ _ h _ ≪≫ τ⟩⟩

section Fibre

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (n : ℕ)
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (n + 1)]

/-- The projection of the projective bundle of a finite locally free module of rank `m + 1` is
smooth. -/
@[ega "IV 17.3.9" "special case"]
theorem smooth_projectiveBundleToBase (m : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (m + 1)] :
    Smooth (projectiveBundleToBase X E) := by
  rw [← DCAG.RelativeProj.bundlePresentationIso_inv_comp_toBase E]
  have := DCAG.ProjectiveBundle.smooth_toBase E
    (DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent E) m
  infer_instance

/-- The projection of the projective bundle of a finite locally free module of rank `m + 1` is
proper. -/
theorem isProper_projectiveBundleToBase_of_rank (m : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (m + 1)] :
    IsProper (projectiveBundleToBase X E) :=
  have := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E (m + 1)
  DCAG.RelativeProj.isProper_projectiveBundleToBase X E

/-- Let `j : S ⟶ X` be a morphism and `F ≅ j^*ℰ`. An isomorphism `P ≅ 𝐏(F)` over `S` that takes
`𝒪(1)` to `L` makes `P` the fibre product of `𝐏(ℰ)` and `S` over `X`, and the inverse image of
`𝒪(1)` on `𝐏(ℰ)` is `L`. -/
private theorem isPullback_and_pullbackPicardHom_of_iso {S P : Scheme.{u}} (j : S ⟶ X)
    (F : S.Modules) [F.IsQuasicoherent] (hF : F ≅ (Scheme.Modules.pullback j).obj E)
    (ψ : P ≅ projectiveBundle S F) (L : P.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L)
    (τ : (Scheme.Modules.pullback ψ.hom).obj (tautologicalDatumTwist F) ≅ L) :
    IsPullback (ψ.hom ≫ DCAG.RelativeProj.projectiveBundleBaseChange j E F hF)
        (ψ.hom ≫ projectiveBundleToBase S F) (projectiveBundleToBase X E) j ∧
      pullbackPicardHom (ψ.hom ≫ DCAG.RelativeProj.projectiveBundleBaseChange j E F hF)
          (DCAG.WeilCohomology.picardClassOf _ (tautologicalDatumTwist E)
            (isInvertible_tautologicalDatumTwist E)) =
        DCAG.WeilCohomology.picardClassOf _ L hL := by
  refine ⟨(DCAG.RelativeProj.isPullback_projectiveBundleToBase_baseChange j E F hF).flip.of_iso
    ψ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp), ?_⟩
  rw [DCAG.SheafOfModules.pullbackPicardHom_comp_apply, pullbackPicardHom_picardClassOf,
    DCAG.WeilCohomology.picardClassOf_eq_of_iso _ _ _ _ (isInvertible_tautologicalDatumTwist F)
      (DCAG.RelativeProj.tautologicalDatumTwistBaseChangeIso j E F hF),
    pullbackPicardHom_picardClassOf]
  exact DCAG.WeilCohomology.picardClassOf_eq_of_iso _ _ _ _ _ τ

/-- Let `ℰ` be finite locally free of rank `n + 1` and `y` a point of `X`. The projective space of
dimension `n` over the residue field of `y` is the fibre product of `𝐏(ℰ)` and the spectrum of the
residue field over `X`, and the inverse image of `𝒪(1)` is `𝒪(1)` in the Picard group. -/
theorem exists_isPullback_projectiveBundle (y : X) :
    ∃ φ : AlgebraicGeometry.Proj
        (DCAG.AlgebraicGeometry.ProjPolyChart.polyGrading (X.residueField y) n) ⟶
        projectiveBundle X E,
      IsPullback φ (projToSpecCoeff (X.residueField y) n) (projectiveBundleToBase X E)
          (X.fromSpecResidueField y) ∧
        pullbackPicardHom φ (DCAG.WeilCohomology.picardClassOf _ (tautologicalDatumTwist E)
            (isInvertible_tautologicalDatumTwist E)) =
          DCAG.WeilCohomology.picardClassOf _
            (DCAG.ProjectiveBundleDeRham.projectiveTwistOne (X.residueField y) n)
            (DCAG.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne _ n) := by
  obtain ⟨U, hyU, ⟨e⟩⟩ := DCAG.ProjectiveBundle.exists_restrict_free E (n + 1) y
  let j : Spec (CommRingCat.of (X.residueField y)) ⟶ X := X.fromSpecResidueField y
  have hj : Set.range j ⊆ U := by
    change Set.range (X.fromSpecResidueField y) ⊆ U
    rw [X.range_fromSpecResidueField]
    simpa using hyU
  obtain ⟨hF⟩ := nonempty_iso_pullback_of_restrict_free E _ U e j hj
  have : (SheafOfModules.free (R := (Spec (CommRingCat.of (X.residueField y))).ringCatSheaf)
      (ULift.{u} (Fin (n + 1)))).IsQuasicoherent := inferInstance
  obtain ⟨ψ, hψ, ⟨τ⟩⟩ := exists_iso_projectiveBundle_free (X.residueField y) n
  have h := isPullback_and_pullbackPicardHom_of_iso E j _ hF ψ _
    (DCAG.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne (X.residueField y) n) τ
  exact ⟨_, hψ ▸ h.1, h.2⟩

end Fibre

end DCAG.ProjectiveBundleFibre
