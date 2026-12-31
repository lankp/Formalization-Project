/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/DivisorDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntersectionNumberDivisor
public import Preliminaries.Categories.Abelian.GraphKernelAdjunction
public import Preliminaries.Categories.Abelian.PointwiseBiproductFunctor
public import Preliminaries.Categories.Adjunction.CounitSplitEpi
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.Categories.Adjunction.UnitSplitEpiTransport
public import Preliminaries.Categories.Comma.Over.PullbackCoherence
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.Categories.EquivalenceRelation.Transfer
public import Preliminaries.Categories.GroupoidInFunctors.HomInverse
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.Categories.MorphismProperty.BaseChangeCommSquare
public import Preliminaries.Categories.Spaces.Perfect.FactorComparisonCounit
public import Preliminaries.Categories.SubfunctorFactor
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.FinitePresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.DerivedLimit.InverseLimitOfAcyclicTower
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsInitialForget
public import Preliminaries.CohomologyOnSites.Modules.SectionUniverseLift
public import Preliminaries.CohomologyOnSites.Sites.Modules.FlatMorphisms.PushforwardInjective
public import Preliminaries.ModulesOnSites.Topologies.CoherentSectionUniverseLift
public import Preliminaries.CommutativeAlgebra.Flat.EqualizerBaseChange
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem
public import Preliminaries.CommutativeAlgebra.ModuleBaseChangePushout
public import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleFaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Valuation.Composite
public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.DerivedCategories.DerivedFunctorLongExactVanishing
public import Preliminaries.DerivedCategories.RightDerivedModuleFinite
public import Preliminaries.DerivedCategories.WeakSerreRightDerivedOfAcyclicComplex
public import Preliminaries.HomologicalAlgebra.HEqCongr
public import Preliminaries.HomologicalAlgebra.Spaces.Perfect.MayerVietorisSplittingMap
public import Preliminaries.ModulesOnSites.ElementSiteExtensionByZero
public import Preliminaries.ModulesOnSites.ExtendScalarsAlongSurjection
public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Presheaf.PushforwardIndexIso
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroQuasiCompact
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationTransport
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUnitEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForgetCounit
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForgetLocalized
public import Preliminaries.ModulesOnSites.Sheaf.ModuleSheafForkReflection
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic
public import Preliminaries.ModulesOnSites.Sheaf.StalkPullbackGerm
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.Etale.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower
public import Preliminaries.MoreOnAlgebra.Valuation.Extension.Defs
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOfModules.ProjRepresentsF1.ZeroNotInvertible
public import Preliminaries.SheavesOfModules.ProjectionFormula.HigherDirectImage
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.CoversTopRefinement
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.DescentAlongLocallySurjective
public import Preliminaries.SitesAndSheaves.GlobalSections.CommRing
public import Preliminaries.SitesAndSheaves.GlobalSections.GlobalSectionsRingHomComposition
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeComposite
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibreRestrict
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.SitesAndSheaves.LocallySurjectiveBaseChange
public import Preliminaries.SitesAndSheaves.LocallySurjectiveCoproduct
public import Preliminaries.SitesAndSheaves.LocallySurjectiveFactorization
public import Preliminaries.SitesAndSheaves.LocallySurjectiveSubfunctor
public import Preliminaries.SitesAndSheaves.PairDisjointCover
public import Preliminaries.SitesAndSheaves.Point.OpensPointModuleFiberStalk
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetFromCoversTop
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetTransport
public import Preliminaries.SitesAndSheaves.QuasiCompact.ModuleFilteredColimitSections
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaRefinement
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Spectral.PrespectralOpenSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.ProductOverBase
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.Algebraization
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.ComplementaryLinearEmbeddings
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffinePushforward
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAssociatedSections
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.Descent.EtaleLocal.FiniteType
public import SchemeTheory.Descent.FpqcOpenImmersion
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.Descent.Germs.FiberDimension
public import SchemeTheory.Descent.LocalOnSourceTopologies.Fppf
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.Descent.LocalProperties.IrreducibleComponents
public import SchemeTheory.Descent.LocalProperties.Jacobson
public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.Descent.LocalProperties.RegularInCodimension
public import SchemeTheory.Descent.QuasiAffineHullDescent
public import SchemeTheory.Descent.Scheme.DescentTransport
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.CartierAffineLocalConverse.Basic
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.InvertibleInternalHom
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import SchemeTheory.EtaleCohomology.Descent.PropertyC
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.EtaleCohomology.Topologies.ChangeOfSites.FppfToEtaleSquares
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.GorensteinPermanence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified.Examples.OverField
public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.ClosedImmersion
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.GroupoidSchemes.EquivalenceRelation.Unramified
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.ArrowDescentEffective
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.DescendedOperations
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.InvariantAffineCover
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.QuotientArrows
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.RestrictionAffineQuotient
public import SchemeTheory.GroupoidSchemes.InvariantOpenSubgroupoid
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.KernelPair
public import SchemeTheory.GroupoidSchemes.Stabilizer.EquivalenceRelationTrivial
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionQuotientImmersion
public import SchemeTheory.LimitsOfSchemes.AffineLimitGlobalSections
public import SchemeTheory.LimitsOfSchemes.DescendingAffineOpens
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Surjective
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.LimitsOfSchemes.SeparatedCoproduct
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocus
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MoreOnGroupoidSchemes.CohenMacaulaySliceBridge
public import SchemeTheory.MoreOnGroupoidSchemes.MaxSliceQuasiFinite
public import SchemeTheory.MoreOnGroupoidSchemes.QuasiFiniteSlice
public import SchemeTheory.MoreOnGroupoidSchemes.ReachMapCoproduct
public import SchemeTheory.MoreOnGroupoidSchemes.ReachMapFiniteTypePoints
public import SchemeTheory.MoreOnGroupoidSchemes.RelativeDimensionLocus
public import SchemeTheory.MoreOnMorphisms.Characterization
public import SchemeTheory.MoreOnMorphisms.Groupoids.Slicing.MaximalSlice
public import SchemeTheory.MoreOnMorphisms.Henselization
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeOpenness
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.Conormal.RelativeDifferentials
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.CoproductImmersion
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Etale.FlatUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.DegreeOneOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleDiagonalDecomposition
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedComposition
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedFlatDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSeparableSections
public import SchemeTheory.MorphismsOfSchemes.FppfSourceLocality
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.MorphismsOfSchemes.SmoothSourceLocalityFiniteness
public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Sheaf
public import SchemeTheory.PropertiesOfSchemes.CharacterizingModulesFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.ClosedSubsetIdeal
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationFromAffine
public import SchemeTheory.PropertiesOfSchemes.FiniteSetInAffineOpen
public import SchemeTheory.PropertiesOfSchemes.LocallyProjective
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.ModulesOverOpenSliceHom
public import SchemeTheory.Schemes.QuasiCoherent.IdealSheafComap
public import SchemeTheory.Schemes.ResidueFieldEvaluation
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.BaseIdealMultiple
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.TopologiesOnSchemes.Fppf.FiniteCoproducts
public import SchemeTheory.TopologiesOnSchemes.Fpqc.CoveringRefinement
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg
public import SchemeTheory.Varieties.Morphisms.Birational.RestrictOpen
public import SchemeTheory.Varieties.NumericalIntersection
public import SchemeTheory.Varieties.SmoothOverField.SeparableClosedPoints
public import SchemeTheory.Varieties.TwistedSheaf.EulerPolynomialProper
public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic

/-!
# The intersection number and the first difference of Euler characteristics

The intersection number `(𝓛_1 ⋯ 𝓛_{d+1} · Z)` is a mixed finite difference of the Euler
characteristics of the twists of `𝒪_Z`. Taking the difference in the first variable first, it is the
intersection number of the other `d` modules with a second closed subscheme `W` as soon as the first
differences on `Z` are the Euler characteristics on `W`. This is the numerical part of
[Stacks, Tag 0BEU].

## Main results

* `AlgebraicGeometry.intersectionNumber_eq_of_sub_eulerCharacteristic_eq`: the reduction from `Z` to
  `W`.

## References

* [Stacks Project, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU)
* [Stacks Project, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP)
* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The numerical content of [Stacks, Tag 0BEU]. Let `Z` be a closed subscheme of dimension at most
`d + 1` and `W` one of dimension at most `d` of a scheme `X` proper over a field, and let
`𝓛_1, …, 𝓛_{d+1}` be invertible `𝒪_X`-modules. If for every `S ⊆ {2, …, d + 1}`, with
`𝓛_S = ⨂_{t ∈ S} 𝓛_t`,

`χ(Z, 𝓛_S|_Z) - χ(Z, 𝓛_1^{⊗ -1} ⊗ 𝓛_S|_Z) = χ(W, 𝓛_S|_W)`,

then `(𝓛_1 ⋯ 𝓛_{d+1} · Z) = (𝓛_2 ⋯ 𝓛_{d+1} · W)`. -/
theorem intersectionNumber_eq_of_sub_eulerCharacteristic_eq (k : Type u) [Field k]
    {X Z W : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : W ⟶ X) [IsClosedImmersion j] (d : ℕ)
    (hd : topologicalKrullDim Z ≤ (d + 1 : ℕ)) (hdW : topologicalKrullDim W ≤ d)
    (L : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L t)]
    (hdiff : ∀ S : Finset (Fin d),
      (@eulerCharacteristic k _ Z (i ≫ f) inferInstance
          (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun t ↦ (Scheme.Modules.pullback i).obj (L t))
            (Fin.cons 0 fun t ↦ if t ∈ S then 1 else 0))
          (isCoherent_twistedSheafUnitPullback k f i L
            (Fin.cons 0 fun t ↦ if t ∈ S then 1 else 0)) : ℤ) -
        (@eulerCharacteristic k _ Z (i ≫ f) inferInstance
          (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun t ↦ (Scheme.Modules.pullback i).obj (L t))
            (Fin.cons (-1) fun t ↦ if t ∈ S then 1 else 0))
          (isCoherent_twistedSheafUnitPullback k f i L
            (Fin.cons (-1) fun t ↦ if t ∈ S then 1 else 0)) : ℤ) =
      (@eulerCharacteristic k _ W (j ≫ f) inferInstance
        (twistedSheaf (SheafOfModules.unit W.ringCatSheaf)
          (fun t : Fin d ↦ (Scheme.Modules.pullback j).obj (L t.succ))
          (fun t ↦ if t ∈ S then 1 else 0))
        (isCoherent_twistedSheafUnitPullback k f j (fun t : Fin d ↦ L t.succ)
          fun t ↦ if t ∈ S then 1 else 0) : ℤ)) :
    intersectionNumber k f i (d + 1) hd L =
      intersectionNumber k f j d hdW fun t : Fin d ↦ L t.succ := by
  obtain ⟨P, hdeg, hP⟩ := exists_eulerPolynomial_twistedSheaf_of_isProper k (i ≫ f)
    (fun t ↦ (Scheme.Modules.pullback i).obj (L t)) (SheafOfModules.unit Z.ringCatSheaf)
    (DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f))
  have hPdeg : P.totalDegree ≤ d + 1 := by
    rcases hdeg with h | h
    · simp [h]
    · exact_mod_cast h.trans ((topologicalKrullDim_subspace_le _ _).trans hd)
  have hval (m : ℤ) (q : ℚ) (S : Finset (Fin d)) (hq : q = m) :
      MvPolynomial.eval
          (Fin.cons q fun l ↦ if l ∈ S then (1 : ℚ) else 0 : Fin (d + 1) → ℚ) P =
        ((@eulerCharacteristic k _ Z (i ≫ f) inferInstance
          (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun t ↦ (Scheme.Modules.pullback i).obj (L t))
            (Fin.cons m fun l ↦ if l ∈ S then (1 : ℤ) else 0))
          (isCoherent_twistedSheafUnitPullback k f i L
            (Fin.cons m fun l ↦ if l ∈ S then (1 : ℤ) else 0)) : ℤ) : ℚ) := by
    subst hq
    exact intCast_finCons_ite m S ▸ hP (Fin.cons m fun l ↦ if l ∈ S then (1 : ℤ) else 0)
  refine Int.cast_injective (α := ℚ) ?_
  rw [intersectionNumber_eq_coeff k f i (d + 1) hd L P hP hPdeg,
    ← MvPolynomial.sum_neg_one_pow_mul_sub_eval_cons_eq_coeff_one P hPdeg 0,
    intersectionNumber_eq_sum_eulerCharacteristic k f j d hdW fun t : Fin d ↦ L t.succ]
  push_cast
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← hdiff S, hval 0 0 S (by norm_num), hval (-1) (0 - 1) S (by norm_num), Int.cast_sub]

end AlgebraicGeometry
