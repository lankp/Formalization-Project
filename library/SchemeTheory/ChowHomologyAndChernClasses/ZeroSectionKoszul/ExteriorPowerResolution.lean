/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ZeroSectionKoszul/ExteriorPowerResolution.lean
StacksFrontier/AlgebraicGeometry/Chow/ZeroSectionKoszul/KoszulCosectionResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import Mathlib.Tactic.Basify
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.InvertibleTransport
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalRingStalks
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGrading
public import Preliminaries.CommutativeAlgebra.LocalCompleteIntersection.FlatAscent
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.KGroup
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.ModulesOnSites.Constructions.DirectSumQuasiCompactSections
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.DirectSumSeparated
public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafFunctor
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorDeterminantTopPower
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteComplexEulerCharacteristic
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.BaseLocalization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerCoherent
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.AlgebraicCurves.NodalUnramifiedSingularSubscheme
public import SchemeTheory.AlgebraicCurves.NodeStalkCompleteIntersection
public import SchemeTheory.AlgebraicCurves.Variety.Curve.RamificationAlgebraicClosure
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SymGenSections
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DerivedTwist
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualExactPairing
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PushforwardUnit
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.Bundle
public import SchemeTheory.ChowHomologyAndChernClasses.RegularImmersion
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.CartierDivisor
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.ColimitsHigherDirect.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorResolution
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.KoszulContractionStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineRestrictTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.FunctorOfPoints
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecClosedImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.Stalk
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.DeRhamCohomology.RegularSequence.ModuleMorphisms
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Descent.TrivialModulePullback
public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.Divisors.PerfectHomomorphism
public import SchemeTheory.Divisors.ReesAlgebraComap
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.RegularImmersion.RelativeSum
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.Divisors.Transform.PerfectComplexCharts
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.GroupoidSchemes.CoherentColimit
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction
public import SchemeTheory.LimitsOfSchemes.PullbackCanonical
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import SchemeTheory.MoreOnFlatness.RestrictionZeroMorphisms
public import SchemeTheory.MoreOnFlatness.Topologies.BlowUpSquares.Shrinking
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ClosureRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Faithful
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.Birational.ClosedDenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeProper
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoCriteria
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberCriterion
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.PointAddition
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic
public import SchemeTheory.PropertiesOfSchemes.KoszulCosection
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.PropertiesOfSchemes.ReducedFiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
public import SchemeTheory.Varieties.EulerChar.BaseFieldInvariance
public import SchemeTheory.Varieties.EulerChar.HilbertPolynomialNumerical
public import SchemeTheory.Varieties.LiftInvertible.DisjointCover
public import SchemeTheory.Varieties.NumericalIntersections.FiniteDominant
public import SchemeTheory.Varieties.NumericalIntersections.Positivity
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple

/-!
# Resolutions by exterior powers

Let `ℰ` be a module on a scheme `Y`, `φ : ℰ ⟶ 𝒪_Y` a cosection and `i : Z ⟶ Y` a closed immersion.
If the Koszul complex `⋯ ⟶ ⋀²ℰ ⟶ ℰ ⟶ 𝒪_Y` is exact in positive degrees and the image of `φ` is the
ideal of `Z`, then it resolves `i_* 𝒪_Z` by the exterior powers of `ℰ`.

## Main definitions

* `DCAG.Chow.ExteriorPowerResolution`: a resolution by exterior powers of an object `F` of `D(𝒪_Y)`:
  a cochain complex `K` with `K^{-n} ≅ ⋀ⁿ ℰ` for every `n ≥ 0` and `K^m = 0` for `m > 0`, together
  with an isomorphism `K ≅ F` in `D(𝒪_Y)`.
* `DCAG.Chow.koszulAugmentation`: the augmentation `K(φ) ⟶ F[0]` of the Koszul complex given by a
  morphism `⋀⁰ℰ ⟶ F` killing the image of the first differential.
* `DCAG.Chow.ExteriorPowerResolution.ofKoszul`: the resolution by exterior powers given by an exact
  augmented Koszul complex.
* `DCAG.Chow.ExteriorPowerResolution.ofClosedImmersion`: for a closed immersion `i : Z ⟶ Y` and a
  cosection `φ : ℰ ⟶ 𝒪_Y`, suppose that at every point `x` of `Y` * either `ψ_x` takes the value
  `1`, or `ℰ_x` has a basis on which `ψ_x` is a Koszul-regular sequence, and * the image of `ψ_x`
  consists of the germs of the functions whose image in `i_*𝒪_Z` vanishes near `x`.

## Main results

* `DCAG.Chow.quasiIso_koszulAugmentation`: if `⋀¹ℰ ⟶ ⋀⁰ℰ ⟶ F ⟶ 0` is exact and the Koszul complex is
  exact in positive degrees, then the augmentation `K(φ) ⟶ F[0]` is a quasi-isomorphism.
* `DCAG.Chow.exact_unitToPushforwardUnit`: if at every point the image of `ψ_x` is the set of germs
  of functions whose image in `i_*𝒪_Z` vanishes near `x`, then `ℰ ⟶ 𝒪_Y ⟶ i_*𝒪_Z` is exact.

## References

* [Stacks Project, Tag 0FEF](https://stacks.math.columbia.edu/tag/0FEF)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory CategoryTheory.Limits

namespace DCAG.Chow

attribute [local instance 10000] HasDerivedCategory.standard

/-- A resolution by exterior powers of an object `F` of `D(𝒪_Y)`: a cochain complex `K` with
`K^{-n} ≅ ⋀ⁿ ℰ` for every `n ≥ 0` and `K^m = 0` for `m > 0`, together with an isomorphism `K ≅ F` in
`D(𝒪_Y)`. -/
structure ExteriorPowerResolution {Y : Scheme.{u}} (F : DerivedCategory Y.Modules)
    (ℰ : Y.Modules) where
  /-- The resolving complex. -/
  complex : CochainComplex Y.Modules ℤ
  /-- Its term in degree `-n` is the `n`-th exterior power of `ℰ`. -/
  termIso : ∀ n : ℕ, complex.X (-(n : ℤ)) ≅ Scheme.Modules.exteriorPower ℰ (n : ℤ)
  /-- It vanishes in positive degrees. -/
  isZero_of_pos : ∀ m : ℤ, 0 < m → IsZero (complex.X m)
  /-- It represents `F`. -/
  iso : Nonempty (DerivedCategory.Q.obj complex ≅ F)

end DCAG.Chow

namespace DCAG.Chow

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {Y : Scheme.{u}} {ℰ : Y.Modules} {φ : ℰ ⟶ SheafOfModules.unit Y.ringCatSheaf}

section Augmentation

variable {F : Y.Modules} (ε : exteriorPower ℰ ((0 : ℕ) : ℤ) ⟶ F)
  (hε : koszulDifferential ℰ φ 0 ≫ ε = 0)

/-- The augmentation `K(φ) ⟶ F[0]` of the Koszul complex given by a morphism `⋀⁰ℰ ⟶ F` killing the
image of the first differential. -/
def koszulAugmentation : koszulChainComplex ℰ φ ⟶
    (HomologicalComplex.single Y.Modules (ComplexShape.down ℕ) 0).obj F :=
  HomologicalComplex.mkHomToSingle (K := koszulChainComplex ℰ φ) ε (fun i hi ↦ by
    obtain rfl : i = 1 := by simpa using hi.symm
    rw [koszulChainComplex_d]
    exact hε)

include hε in
/-- If `⋀¹ℰ ⟶ ⋀⁰ℰ ⟶ F ⟶ 0` is exact and the Koszul complex is exact in positive degrees, then the
augmentation `K(φ) ⟶ F[0]` is a quasi-isomorphism. -/
theorem quasiIso_koszulAugmentation
    (hex : (ShortComplex.mk (koszulDifferential ℰ φ 0) ε hε).Exact) (hepi : Epi ε)
    (hK : ∀ n : ℕ, (koszulChainComplex ℰ φ).ExactAt (n + 1)) :
    QuasiIso (koszulAugmentation ε hε) := by
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · have hf : (koszulAugmentation ε hε).f 0 =
          ε ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 F).inv :=
        HomologicalComplex.mkHomToSingle_f _ _
      refine ⟨?_, ?_⟩
      · refine (ShortComplex.exact_iff_of_iso ?_).2 hex
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 F) ?_ ?_
        · change 𝟙 _ ≫ koszulDifferential ℰ φ 0 = (koszulChainComplex ℰ φ).d 1 0 ≫ 𝟙 _
          rw [Category.comp_id, Category.id_comp]
          exact (koszulChainComplex_d ℰ φ 0).symm
        · change 𝟙 _ ≫ ε = (koszulAugmentation ε hε).f 0 ≫ _
          exact ((congrArg (fun k ↦ k ≫ _) hf).trans ((Category.assoc _ _ _).trans
            ((congrArg (fun k ↦ ε ≫ k) (Iso.inv_hom_id _)).trans (Category.comp_id ε)))).symm
      · change Epi ((koszulAugmentation ε hε).f 0)
        exact hf ▸ epi_comp ε _
    · exact (koszulChainComplex ℰ φ).shape 0 0 (by simp)
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact hK n
    · exact HomologicalComplex.exactAt_single_obj _ _ _ _ (Nat.succ_ne_zero n)

/-- The resolution by exterior powers given by an exact augmented Koszul complex. -/
def ExteriorPowerResolution.ofKoszul
    (hex : (ShortComplex.mk (koszulDifferential ℰ φ 0) ε hε).Exact) (hepi : Epi ε)
    (hK : ∀ n : ℕ, (koszulChainComplex ℰ φ).ExactAt (n + 1)) :
    ExteriorPowerResolution ((DerivedCategory.singleFunctor Y.Modules 0).obj F) ℰ where
  complex := (koszulChainComplex ℰ φ).extend ComplexShape.embeddingDownNat
  termIso n := (koszulChainComplex ℰ φ).extendXIso ComplexShape.embeddingDownNat (by simp)
  isZero_of_pos m hm := (koszulChainComplex ℰ φ).isZero_extend_X _ m fun i hi ↦ by
    simp only [ComplexShape.embeddingDownNat_f] at hi
    lia
  iso := by
    have := quasiIso_koszulAugmentation ε hε hex hepi hK
    have : QuasiIso (HomologicalComplex.extendMap (koszulAugmentation ε hε)
        ComplexShape.embeddingDownNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance
    exact ⟨asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap (koszulAugmentation ε hε)
        ComplexShape.embeddingDownNat)) ≪≫
      DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso _ F 0 0 (by simp)) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ Y.Modules 0).app F).symm⟩

end Augmentation

section ClosedImmersion

variable (φ) {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
/-- If at every point the image of `ψ_x` is the set of germs of functions whose image in `i_*𝒪_Z`
vanishes near `x`, then `ℰ ⟶ 𝒪_Y ⟶ i_*𝒪_Z` is exact. -/
theorem exact_unitToPushforwardUnit
    (h : ∀ (x : Y) (U : Y.Opens) (hx : x ∈ U) (a : Γ(Y, U)),
      TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj
          (SheafOfModules.unit Z.ringCatSheaf)).val.presheaf U x hx
          ((ClosedImmersionCoherentImage.unitToPushforwardUnit i).val.app (Opposite.op U) a) = 0 ↔
        TopCat.Presheaf.germ Y.sheaf.obj U x hx a ∈ LinearMap.range (koszulStalkDual φ x)) :
    ∃ hφ : φ ≫ ClosedImmersionCoherentImage.unitToPushforwardUnit i = 0,
      (ShortComplex.mk φ _ hφ).Exact := by
  set M := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
  set ε := ClosedImmersionCoherentImage.unitToPushforwardUnit i
  have hφ : φ ≫ ε = 0 := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    refine TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ U.unop _ _ fun x hx ↦ ?_
    refine ((h x U.unop hx _).2 ⟨_, koszulStalkDual_germ φ x U.unop hx m⟩).trans ?_
    exact (map_zero _).symm
  refine ⟨hφ, ?_⟩
  refine (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact Y.ringCatSheaf
    (ShortComplex.mk φ ε hφ)).2 fun x ↦ ?_
  rw [ShortComplex.ab_exact_iff_function_exact]
  change Function.Exact (PresheafOfModules.stalkMapL x φ.val) (PresheafOfModules.stalkMapL x ε.val)
  intro y
  obtain ⟨U, hx, a, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (SheafOfModules.unit Y.ringCatSheaf).val.presheaf y
  refine (Iff.of_eq (congrArg (fun z ↦ z = 0)
    (PresheafOfModules.stalkMapL_germ x ε.val U hx a))).trans ?_
  refine (h x U hx a).trans ?_
  rw [← DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv_germ Y.sheaf x U hx a]
  exact exists_congr fun _ ↦
    (DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv Y.sheaf x).injective.eq_iff

/-- For a closed immersion `i : Z ⟶ Y` and a cosection `φ : ℰ ⟶ 𝒪_Y`, suppose that at every point
`x` of `Y` * either `ψ_x` takes the value `1`, or `ℰ_x` has a basis on which `ψ_x` is a
Koszul-regular sequence, and * the image of `ψ_x` consists of the germs of the functions whose image
in `i_*𝒪_Z` vanishes near `x`. -/
@[sga "6 III 1.1.2", sga "6 VIII 1.4" "partial"]
def ExteriorPowerResolution.ofClosedImmersion (r : ℕ)
    (hA : ∀ x : Y, (∃ e, koszulStalkDual φ x e = 1) ∨
      ∃ b : Module.Basis (Fin r) ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)
          ↑(TopCat.Presheaf.stalk ℰ.val.presheaf x),
        Koszul.IsKoszulRegular fun j ↦ koszulStalkDual φ x (b j))
    (hH : ∀ (x : Y) (U : Y.Opens) (hx : x ∈ U) (a : Γ(Y, U)),
      TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj
          (SheafOfModules.unit Z.ringCatSheaf)).val.presheaf U x hx
          ((ClosedImmersionCoherentImage.unitToPushforwardUnit i).val.app (Opposite.op U) a) = 0 ↔
        TopCat.Presheaf.germ Y.sheaf.obj U x hx a ∈ LinearMap.range (koszulStalkDual φ x)) :
    ExteriorPowerResolution ((DerivedCategory.singleFunctor Y.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))) ℰ :=
  let β := (SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit
  let ε := ClosedImmersionCoherentImage.unitToPushforwardUnit i
  let α := (SheafOfModules.algebras _ ℰ).exteriorGeneratorIso
  have hφ := (exact_unitToPushforwardUnit φ i hH).1
  have hex := (exact_unitToPushforwardUnit φ i hH).2
  have hkey : α.hom ≫ koszulDifferential ℰ φ 0 ≫ β.hom = φ :=
    (congrArg (· ≫ koszulDifferential ℰ φ 0 ≫ β.hom)
      (SheafOfModules.algebras _ ℰ).exteriorGeneratorIso_hom).trans
      (exteriorGenerator_comp_koszulDifferential_zero ℰ φ)
  have hd : koszulDifferential ℰ φ 0 ≫ β.hom = α.inv ≫ φ :=
    (Iso.inv_hom_id_assoc α _).symm.trans (congrArg (α.inv ≫ ·) hkey)
  have hε : koszulDifferential ℰ φ 0 ≫ β.hom ≫ ε = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε) hd).trans
      ((Category.assoc _ _ _).trans ((congrArg (α.inv ≫ ·) hφ).trans comp_zero)))
  let e : ShortComplex.mk (koszulDifferential ℰ φ 0) (β.hom ≫ ε) hε ≅ ShortComplex.mk φ ε hφ :=
    ShortComplex.isoMk α.symm β (Iso.refl _) hd.symm (by simp)
  ExteriorPowerResolution.ofKoszul (β.hom ≫ ε) hε ((ShortComplex.exact_iff_of_iso e).2 hex)
    (@epi_comp _ _ _ _ _ β.hom inferInstance ε
      (ClosedImmersionCoherentImage.epi_unitToPushforwardUnit i))
    (koszulChainComplex_exactAt_succ_of_forall φ hA)

end ClosedImmersion

end DCAG.Chow
