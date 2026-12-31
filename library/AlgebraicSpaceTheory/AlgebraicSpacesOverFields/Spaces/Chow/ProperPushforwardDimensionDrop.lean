/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/ProperPushforwardDimensionDrop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GenericPoint
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GeometricStalkExactness
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.TranscendenceDegreeBound
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ClosedImmersionStalk
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealSheafSmulTop
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteOverDenseOpenSubspace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.MorphismDescentTargetChart
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProperMorphismDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.UnramifiedMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionDenseOpenInSchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZariskiMainTheoremGeneral
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedInvertibleTrivial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionComplexLevel
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AugmentedEtale
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.BaseLocalization
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.Descent.QuasicoherentAbelian
public import SchemeTheory.Divisors.AssociatedPoints.RelativeWeakAssassin
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.AffineQuotientPoints
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantAffineOpen
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairDerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineCoborder
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import SchemeTheory.Varieties.FindingAffineOpens.CommonAffineOpenOfDimensionOnePointsFiniteComponents

/-!
# Schematic open charts of an integral algebraic space

Let `X` be an algebraic space over `S`, and `β : h_V ⟶ X` an open immersion from a scheme.

## Main results

* `AlgebraicGeometry.Space.isOpenEmbedding_pointsMap_pointsEquivScheme_symm`: the points of `V` form
  an open subset of `|X|`
* `AlgebraicGeometry.Space.isIntegral_toScheme_obj_of_isOpenImmersion`,
  `AlgebraicGeometry.Space.isLocallyNoetherian_toScheme_obj_of_isOpenImmersion`: `V` is integral or
  locally Noetherian if `X` is
* `AlgebraicGeometry.Space.pointsMap_pointsEquivScheme_symm_genericPoint`: the generic point of `V`
  goes to that of `X`

## References

* [Stacks Project, Tag 0ADD](https://stacks.math.columbia.edu/tag/0ADD)
* [Stacks Project, Tag 0EQC](https://stacks.math.columbia.edu/tag/0EQC)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### The scheme of an open chart -/

section OpenChart

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {V : BigFppfOver B S hS} (β : yoneda.obj V ⟶ X) (hβ : IsOpenImmersion B S hS β)

include hX hβ in
/-- Let `β : h_V ⟶ X` be an open immersion.  The map from the points of the scheme `V` to `|X|` is
an open embedding. -/
theorem isOpenEmbedding_pointsMap_pointsEquivScheme_symm :
    Topology.IsOpenEmbedding
      (pointsMap B S hS (yoneda.obj V) β ∘ (pointsEquivScheme B S hS V).symm) := by
  have hβet : IsEtale B S hS β := isEtale_of_isOpenImmersion B S hS hβ
  have _ : Mono β := mono_of_isOpenImmersion B S hS _ hβ
  refine Topology.IsOpenEmbedding.comp ?_ (schemePointsHomeomorph B S hS V).symm.isOpenEmbedding
  exact .of_continuous_injective_isOpenMap (continuous_pointsMap B S hS β)
    (pointsMap_injective_of_mono B S hS β)
    (isOpenMap_pointsMap_of_isEtale B S hS β (isAlgebraicSpace_yoneda B S hS V) hX hβet)

include hX hβ in
/-- A nonempty scheme with an open immersion into an integral algebraic space is integral. -/
theorem isIntegral_toScheme_obj_of_isOpenImmersion (hInt : IsIntegralSpace B S hS X)
    [Nonempty ((BigFppfOver.toScheme B S hS).obj V)] :
    IsIntegral ((BigFppfOver.toScheme B S hS).obj V) := by
  have _ : IrreducibleSpace (points B S hS X) := hInt.2.2
  have _ : IrreducibleSpace ((BigFppfOver.toScheme B S hS).obj V) :=
    (isOpenEmbedding_pointsMap_pointsEquivScheme_symm B S hS hX β hβ).irreducibleSpace
  have _ : IsReduced ((BigFppfOver.toScheme B S hS).obj V) :=
    (exists_atlas_iff_forall_etale B S hS X (fun Y : Scheme.{u} ↦ IsReduced Y) hX).mp
      hInt.1 V β (presheaf_etale_of_isOpenImmersion B S hS hβ)
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩

include hX hβ in
/-- A scheme with an open immersion into a locally Noetherian algebraic space is locally Noetherian.
-/
theorem isLocallyNoetherian_toScheme_obj_of_isOpenImmersion
    (hN : HasEtaleLocalProperty B S hS X (fun Y : Scheme.{u} ↦ IsLocallyNoetherian Y)) :
    IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
  (exists_atlas_iff_forall_etale B S hS X (fun Y : Scheme.{u} ↦ IsLocallyNoetherian Y) hX).mp
    hN V β (presheaf_etale_of_isOpenImmersion B S hS hβ)

include hβ in
/-- Let `X` be an integral algebraic space and `β : h_V ⟶ X` an open immersion with `V` irreducible.
The generic point of `V` goes to the generic point of `X`. -/
theorem pointsMap_pointsEquivScheme_symm_genericPoint (hInt : IsIntegralSpace B S hS X)
    [IrreducibleSpace ((BigFppfOver.toScheme B S hS).obj V)] :
    pointsMap B S hS (yoneda.obj V) β
        ((pointsEquivScheme B S hS V).symm
          (_root_.genericPoint ((BigFppfOver.toScheme B S hS).obj V))) =
      genericPoint B S hS hX hInt := by
  have _ : IrreducibleSpace (points B S hS X) := hInt.2.2
  have _ : T0Space (points B S hS X) := t0Space_points_of_isDecentSpace B S hS hX hInt.2.1
  set j := pointsMap B S hS (yoneda.obj V) β ∘ (pointsEquivScheme B S hS V).symm with hj
  have hjemb := isOpenEmbedding_pointsMap_pointsEquivScheme_symm B S hS hX β hβ
  have hgen : IsGenericPoint (j (_root_.genericPoint ((BigFppfOver.toScheme B S hS).obj V)))
      Set.univ := by
    have hdense : Dense (Set.range j) :=
      hjemb.isOpen_range.dense (Set.range_nonempty _)
    have hsub : Set.range j ⊆
        closure {j (_root_.genericPoint ((BigFppfOver.toScheme B S hS).obj V))} := by
      have himg := image_closure_subset_closure_image (s :=
        {_root_.genericPoint ((BigFppfOver.toScheme B S hS).obj V)}) hjemb.continuous
      rw [Set.image_singleton, (genericPoint_spec ((BigFppfOver.toScheme B S hS).obj V)).def,
        Set.image_univ] at himg
      exact himg
    change closure {j (_root_.genericPoint ((BigFppfOver.toScheme B S hS).obj V))} = Set.univ
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_eq]
    exact closure_minimal hsub isClosed_closure
  exact hgen.eq (isGenericPoint_genericPoint B S hS hX hInt)

end OpenChart

end AlgebraicGeometry.Space
