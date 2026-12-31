/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ContractedDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentablePresheafFieldPoints
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentDerivedCategory
public import Preliminaries.Categories.Adjunction.LiftedConjugate
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapTransport
public import Preliminaries.Categories.Adjunction.RestrictMates
public import Preliminaries.Categories.Adjunction.UnitCommutativeEnd
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.Limits.PullbackChartPasting
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.Categories.Monoidal.FunctorTensorIso
public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
public import Preliminaries.Categories.Monoidal.PullbackComparisonDevissage
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.Categories.Shift.ShiftSequenceShiftedHom
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackBraided
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidalModels
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictFunctorInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorCoproducts
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.RestrictedPushforwardComposite
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.DerivedTensor.Coproducts
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CommutativeAlgebra.Category.Ring.FilteredColimitComparison
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.StrictTensorProduct
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.DerivedCategory.ExtSingleIsGE
public import Preliminaries.DerivedCategories.FullSubcategoryGenerator
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.KGroup.Ring
public import Preliminaries.DerivedCategories.ProjectiveSpace.ExampleGenerator.GenBiproduct
public import Preliminaries.DerivedCategories.RightDerivedLinear
public import Preliminaries.DerivedCategories.StupidTruncationLE
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFullyFaithful
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LargeModuleUniverse
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleNonzero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapDerivedCategorySquare
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.StandardModuleCatModel
public import Preliminaries.MoreOnAlgebra.DerivedLinear
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Preliminaries.MoreOnAlgebra.Devissage.NatTransOnDerivedModulesByShifts
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.MoreOnAlgebra.LocalCohomology.TopLocalCohomology
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Tensor
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeMorEqLax.LaxIdentification
public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityVanishing
public import Preliminaries.MoreOnAlgebra.TensorComparisonFactors
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RankDecomposition
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import Preliminaries.SheavesOfModules.ProjectionFormula.HigherDirectImage
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import Preliminaries.SheavesOfModules.StalkRestrictScalarsDerived
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SitesAndSheaves.LocallySurjectiveFactorization
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Connected.ContractedLocus
public import SchemeTheory.AlgebraicCurves.ComplementaryCurve.IntersectionNodes
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.AlgebraicCurves.GeometricallyReducedCohenMacaulay
public import SchemeTheory.AlgebraicCurves.NodalUnramifiedSingularSubscheme
public import SchemeTheory.AlgebraicCurves.VanishingResults.AutomaticProperties
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingSheafClauseFive
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperSupport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Support.SchemeTheoreticCoherent
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.LocallyFree
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.FiniteFibres
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.DerivedGlobalSectionsLinear
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.PinnedTwist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceTwist
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import SchemeTheory.Descent.EtaleLocal.QuasiFiniteLocalAtSource
public import SchemeTheory.Descent.Germ.EtaleLocalCriterion
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.Germs.FiberDimension
public import SchemeTheory.Descent.QuasiAffineHullDescent
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Descent.SchemeProperty.Reduced
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal
public import SchemeTheory.Descent.SmoothDescent
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.Divisors.AssociatedPoints.Mono
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.Divisors.Meromorphic.TorsionFree
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.Reflexive.HullExtensionUniqueness
public import SchemeTheory.Divisors.TorsionFree.Submodule
public import SchemeTheory.Divisors.Transform.PerfectComplexCharts
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.MoreOnFlatness.SchemeTheoreticImage.ImmersionClosure
public import SchemeTheory.MoreOnMorphisms.Henselization
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.ChartRestrictScalars
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.TorDimensionOpenBase
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeBoundedComplex
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.Birational.ClosedDenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.CoproductImmersion
public import SchemeTheory.MorphismsOfSchemes.Etale.FiberMaximalIdeal
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
public import SchemeTheory.MorphismsOfSchemes.Integral.GoingDownNormal
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoCriteria
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.MorphismsOfSchemes.Smooth.FibreRegularity
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidalModelComparison
public import SchemeTheory.PropertiesOfSchemes.DimensionFunctionClosure
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Schemes.ResidueFieldEvaluation
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.Curve.DegreeFieldExtension
public import SchemeTheory.Varieties.Curve.ProjectiveCompletionDiscreteValuation
public import SchemeTheory.Varieties.Curve.PullbackDegree
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg
public import SchemeTheory.Varieties.InvertibleModuleEndomorphismOverField
public import SchemeTheory.Varieties.NumericalIntersection
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic
public import SchemeTheory.Varieties.Smooth.RegularStalk

/-!
# Degrees of pullbacks of invertible modules to contracted and non-contracted curves

Let `g : C ⟶ Y` be a morphism of schemes and `L` an invertible `𝒪_Y`-module.

* If `g` maps `C` to a single point, then `g^* L ≅ 𝒪_C`. If `C` is moreover proper of dimension at
  most one over a field, then `g^* L` has degree zero.
* If `C` is irreducible and Noetherian of dimension at most one and `g` is proper with an image that
  is not a point, then `g` is finite.
* If `g` is a non-constant morphism of proper curves over a field, then the degree of `g^* L` is the
  degree of the extension of function fields times the degree of `L`.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `Scheme.Modules.nonempty_pullback_iso_unit_of_forall_eq`: the pullback along a morphism with
  one-point image is trivial.
* `invertibleCurveDegree_pullback_eq_zero_of_forall_eq`: its degree is zero.
* `isDiscrete_preimage_singleton_of_not_subsingleton_range`: the fibers of a non-constant closed map
  from an irreducible space of dimension at most one are discrete.
* `Scheme.Hom.isFinite_of_not_subsingleton_range`: a proper morphism from an irreducible scheme of
  dimension at most one is finite unless its image is a point.
* `invertibleCurveDegree_pullback_eq_degreeOver_mul`: `deg(h^* L) = [R(C) : R(D)] · deg(L)` for a
  non-constant morphism `h : C ⟶ D` of proper curves.

## References

* [Stacks Project, Tag 0AYZ](https://stacks.math.columbia.edu/tag/0AYZ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

section Trivial

/-- Let `g : C ⟶ Y` be a morphism of schemes that maps every point to the same point `y`. Then `g^*
L ≅ 𝒪_C` for every invertible `𝒪_Y`-module `L`. -/
theorem Scheme.Modules.nonempty_pullback_iso_unit_of_forall_eq {C Y : Scheme.{u}} (g : C ⟶ Y)
    (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L]
    (y : Y) (hg : ∀ z, g.base z = y) :
    Nonempty ((Scheme.Modules.pullback g).obj L ≅ Scheme.unitModule C) := by
  obtain ⟨V, hyV, ⟨eV⟩⟩ := DCAG.Divisors.hasTrivializingTargetCover_of_isFinite (𝟙 Y) L y
  let W : Y.Opens := 𝟙 Y ⁻¹ᵁ V
  have hrange : Set.range g.base ⊆ (W.ι.opensRange : Set Y) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.opensRange_ι]
    exact (hg z).symm ▸ hyV
  let g' : C ⟶ W := IsOpenImmersion.lift W.ι g hrange
  have hg' : g' ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  let eW : (Scheme.Modules.pullback W.ι).obj L ≅ Scheme.unitModule W :=
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app L).symm ≪≫ eV
  exact ⟨((Scheme.Modules.pullbackCongr hg').app L).symm ≪≫
    ((Scheme.Modules.pullbackComp g' W.ι).app L).symm ≪≫
    (Scheme.Modules.pullback g').mapIso eW ≪≫ Scheme.Modules.pullbackUnitIso g'⟩

/-- Let `C` be proper of dimension at most one over a field and let `g : C ⟶ Y` be a morphism of
schemes that maps every point to the same point `y`. Then `deg(g^* L) = 0` for every invertible
`𝒪_Y`-module `L`. -/
theorem invertibleCurveDegree_pullback_eq_zero_of_forall_eq (k : Type u) [Field k]
    {C Y : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim C ≤ 1)
    (g : C ⟶ Y) (L : Y.Modules) [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (y : Y) (hg : ∀ z, g.base z = y) :
    invertibleCurveDegree k f hdim ((Scheme.Modules.pullback g).obj L) = 0 := by
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_iso_unit_of_forall_eq g L y hg
  exact invertibleCurveDegree_eq_zero_of_iso_unit k f hdim _ e

end Trivial

section Finite

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isClosed_singleton_of_ne_genericPoint [IrreducibleSpace X] [QuasiSober X]
    [T0Space X] (hdim : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  refine (isClosed_singleton_or_closure_mem_irreducibleComponents hdim x).resolve_right fun hc ↦ ?_
  rw [irreducibleComponents_eq_singleton] at hc
  exact hx ((genericPoint_spec X).eq (isGenericPoint_def.2 hc)).symm

/-- Let `X` be an irreducible Noetherian sober `T₀` space of dimension at most one and let `g : X →
Y` be a continuous closed map whose image has more than one point. Then every fiber of `g` is
discrete. -/
theorem isDiscrete_preimage_singleton_of_not_subsingleton_range [IrreducibleSpace X]
    [NoetherianSpace X] [QuasiSober X] [T0Space X] (hdim : topologicalKrullDim X ≤ 1)
    {g : X → Y} (hg : Continuous g) (hcl : IsClosedMap g) (hne : ¬ (Set.range g).Subsingleton)
    (y : Y) : IsDiscrete (g ⁻¹' {y}) := by
  have hη : ¬ IsClosed ({g (genericPoint X)} : Set Y) := fun hc ↦ hne <| by
    have h (z : X) : g z = g (genericPoint X) := (hc.preimage hg).closure_subset_iff.2
      (Set.singleton_subset_iff.2 rfl) ((genericPoint_spec X).def.symm ▸ Set.mem_univ z)
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [h a, h b]
  have hy (x : X) (hx : g x = y) (hxη : x ≠ genericPoint X) : IsClosed ({y} : Set Y) := by
    simpa [hx] using hcl _ (isClosed_singleton_of_ne_genericPoint hdim hxη)
  by_cases hyη : g (genericPoint X) = y
  · have hF : (g ⁻¹' {y}).Subsingleton := (Set.subsingleton_singleton (a := genericPoint X)).anti
      fun x hx ↦ by_contra fun hxη ↦ hη (hyη ▸ hy x hx hxη)
    have := hF.coe_sort
    exact ⟨inferInstance⟩
  · have hx (x) (hx : x ∈ g ⁻¹' {y}) : x ≠ genericPoint X := fun h ↦ hyη (h ▸ hx)
    have hfin : (g ⁻¹' {y}).Finite := by
      obtain hF | ⟨x₀, hx₀⟩ := (g ⁻¹' {y}).eq_empty_or_nonempty
      · exact hF ▸ Set.finite_empty
      · refine DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim
          ((hy x₀ hx₀ (hx x₀ hx₀)).preimage hg) fun C hC hCF ↦ ?_
        rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
        exact hyη (hCF (hC ▸ Set.mem_univ _))
    exact hfin.isDiscrete_of_subset_closedPoints fun x h ↦
      isClosed_singleton_of_ne_genericPoint hdim (hx x h)

/-- Let `C` be an irreducible Noetherian scheme of dimension at most one and let `g : C ⟶ Y` be a
proper morphism whose image is not a point. Then `g` is finite. See also [SGA, 1 VIII 6.1]. -/
theorem Scheme.Hom.isFinite_of_not_subsingleton_range {C Y : Scheme.{u}} (g : C ⟶ Y) [IsProper g]
    [IrreducibleSpace C] [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    (hne : ¬ (Set.range g.base).Subsingleton) : IsFinite g := by
  have : LocallyQuasiFinite g := locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
    fun y ↦ isDiscrete_preimage_singleton_of_not_subsingleton_range hdim g.continuous
      g.isClosedMap hne y
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

end Finite

section NonContracted

/-- Let `h : C ⟶ D` be a non-constant morphism of proper curves over a field. Then `deg(h^* L) =
[R(C) : R(D)] · deg(L)` for every invertible `𝒪_D`-module `L`. This is [Stacks, Tag 0AYZ] in rank
one. -/
theorem invertibleCurveDegree_pullback_eq_degreeOver_mul (k : Type u) [Field k]
    {C D : Scheme.{u}} (πC : C ⟶ Spec (.of k)) (πD : D ⟶ Spec (.of k)) [IsCurve k πC]
    [IsCurve k πD] [IsProper πC] [IsProper πD] (h : C ⟶ D) (hh : h ≫ πD = πC)
    (hnc : ¬ ∃ y : D, ∀ x : C, h.base x = y) (L : D.Modules)
    [DCAG.SheafOfModules.IsInvertible D.presheaf D.ringCatSheaf.2 L] :
    invertibleCurveDegree k πC (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πC)))
        ((Scheme.Modules.pullback h).obj L) =
      (@degreeOver C D h _ _ (locallyOfFiniteType_of_isCurve_comp k πC πD h hh)
          (isDominant_of_not_constant k πC πD h hnc) : ℤ) *
        invertibleCurveDegree k πD (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := πD))) L := by
  rw [invertibleCurveDegree_eq_curveDegree_one, invertibleCurveDegree_eq_curveDegree_one]
  exact curveDegree_pullback_eq_degreeOver_mul k πC πD h hh hnc L 1

end NonContracted

end AlgebraicGeometry
