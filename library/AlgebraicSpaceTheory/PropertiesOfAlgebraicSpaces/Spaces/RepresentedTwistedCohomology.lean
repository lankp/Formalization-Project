/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedTwistedCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PicardTransport
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCongr
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.QuasicoherentIdeal
public import SchemeTheory.EtaleCohomology.Picard.SmallEtaleAssociatedModulePicard
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentCohomologyComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralGenericallyFinite
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralDominantMorphism
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChowTwistWitness
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Height
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionLocalRings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.IsomorphismLocusOnBase
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.RegularAlterationImpliedProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.CohomologyOverBaseUniverseLift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.HigherDirectImageLeray
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.CohomologyOnSites.Topologies.CoherentSectionUniverseLift
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRankIdeal
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import SchemeTheory.Varieties.TwistedSheaf.EulerPolynomialProper
public import SchemeTheory.Varieties.TwistedSheaf.Basic

/-!
# Twisted cohomology on a represented algebraic space

Let `U` be an object of the big fppf site over `S`, with underlying scheme `T`.  Write
`Φ = (−)ᵃ` for the passage from `𝒪_T`-modules to modules on the small étale site of the
algebraic space `yoneda.obj U`: the associated module on the small étale site of `T`
(`AlgebraicGeometry.SmallEtale.associatedModule`) followed by the identification of that site
with the small étale site of `yoneda.obj U`
(`AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`).  On quasi-coherent modules
`Φ` is the equivalence of Stacks 03DX,
`AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`.

This file shows that `Φ` is compatible with twisting by integer tensor powers of invertible
modules, and concludes that the cohomology of a twist on a represented space proper over a field
`k` has the dimension of the Zariski cohomology of the corresponding twist on the scheme.

## Main results

* `isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule`, in the
  namespace `AlgebraicGeometry.Space`: `Φ` carries invertible modules to invertible modules, by
      Stacks 03EL at the two comparisons and
  `DCAG.SheafOfModules.Picard.isInvertible_map_obj`.

## Implementation notes

On the side of the algebraic space the tensor products and powers are stated at the spelling of
`AlgebraicGeometry.Space.twistStep`, whose category and topology are the projections of
`AlgebraicGeometry.Space.smallEtaleRingedSite`; the comparisons of Stacks 03EL are stated at the
topology `AlgebraicGeometry.Space.SmallEtale.topology`.  The two are definitionally equal, but
instance search does not see it, so the equivalence instances for tensoring with an invertible
module are passed explicitly.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- **`Φ` carries the structure sheaf to the structure sheaf**, in the packaging of
`DCAG.SheafOfModules.Picard.UnitIso`: the associated module of `𝒪_T` is the structure sheaf of
the small étale site of `T`, which the identification of sites carries to the structure sheaf of
`yoneda.obj U` on the nose. -/
def representedAssociatedModuleUnitIso :
    DCAG.SheafOfModules.Picard.UnitIso.{u, u, u, u + 1, u}
      (J₂ := SmallEtale.topology B S hS (yoneda.obj U))
          ((BigFppfOver.toScheme B S hS).obj U).presheaf
      (_root_.AlgebraicGeometry.SmallEtale.zariskiStructureIsSheaf _)
      (structurePresheaf B S hS (yoneda.obj U))
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
          (representedSmallEtaleModuleEquivalence B S hS U).functor) :=
  (representedSmallEtaleModuleEquivalence B S hS U).functor.mapIso
    (_root_.AlgebraicGeometry.SmallEtale.associatedModulePicardUnitIso (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) ≪≫ Iso.refl _

/-- **`Φ` carries the tensor product sheaf to the tensor product sheaf**, in the packaging of
`DCAG.SheafOfModules.Picard.TensorIso`: Stacks 03EL for the associated module
(`AlgebraicGeometry.SmallEtale.associatedModuleTensorIso'`) followed by its compatibility with the
identification of sites (`AlgebraicGeometry.Space.representedSmallEtaleModuleTensorIso`). -/
def representedAssociatedModuleTensorIso :
    DCAG.SheafOfModules.Picard.TensorIso.{u, u, u, u + 1, u}
      (J₂ := SmallEtale.topology B S hS (yoneda.obj U))
          ((BigFppfOver.toScheme B S hS).obj U).presheaf
      (_root_.AlgebraicGeometry.SmallEtale.zariskiStructureIsSheaf _)
      (structurePresheaf B S hS (yoneda.obj U))
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
          (representedSmallEtaleModuleEquivalence B S hS U).functor) := fun L N =>
  (representedSmallEtaleModuleEquivalence B S hS U).functor.mapIso
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleTensorIso' (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property L N) ≪≫
    representedSmallEtaleModuleTensorIso B S hS U _ _

/-- **The module on `yoneda.obj U` associated with an invertible `𝒪_T`-module is invertible.** -/
theorem isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule
    (L : ((BigFppfOver.toScheme B S hS).obj U).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj U).presheaf
      (_root_.AlgebraicGeometry.SmallEtale.zariskiStructureIsSheaf _) L) :
    DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS (yoneda.obj U))
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).O).property
      ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj L)) :=
  DCAG.SheafOfModules.Picard.isInvertible_map_obj _ _ _ _ _
    (representedAssociatedModuleUnitIso B S hS U) (representedAssociatedModuleTensorIso B S hS U)
    L hL

end AlgebraicGeometry.Space
