/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/SiblingFunctors/CoherentDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SiblingFunctors.BoundedFunctorTriangulated
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalStrictlyPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafUnitEvaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightUnitorNaturality
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeRestriction
public import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Length.Finiteness
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryBounded
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.IsIsoLocalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.ExtRegularElement
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Preliminaries.MoreOnAlgebra.Perfect.Regular
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.UnitStalk
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Affine
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.ColimitsHigherDirect.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.Orlov.SkyscraperUnit
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.GroupoidSchemes.CoherentColimit
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic

/-!
# Modules supported at a closed point

## Main results

* `AlgebraicGeometry.isIso_stalkSkyscraperAdjunction_unit_app`: a module supported at a closed point
  is the skyscraper of its stalk.

## References

* [Stacks Project, Tag 0G0C](https://stacks.math.columbia.edu/tag/0G0C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

open ExtensionByZeroModules

section IsolatedPoint

open DCAG.AlgebraicGeometry.DerivedVarieties.Orlov in
/-- A module supported at a closed point `x` is the skyscraper of its stalk: the unit of the
adjunction between the stalk and the skyscraper is an isomorphism. -/
lemma isIso_stalkSkyscraperAdjunction_unit_app {X : Scheme.{u}} (x : X)
    (hx : IsClosed ({x} : Set X)) (M : SheafOfModules.{u} X.ringCatSheaf)
    (hM : SheafOfModules.supp M ⊆ {x}) :
    IsIso ((SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf x).unit.app M) := by
  rw [_root_.AlgebraicGeometry.SheafOfModules.isIso_iff_forall_isIso_stalkFunctor_map]
  intro y
  by_cases hy : y = x
  · subst hy
    have := isIso_stalkSkyscraperAdjunction_counit X y
    exact IsIso.of_isIso_fac_right
      ((SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf y).left_triangle_components M)
  · have h0 : IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf y).obj M) :=
      (Scheme.Modules.notMem_supp_iff_isZero_stalk M y).mp fun h ↦ hy (hM h)
    have h1 := isZero_stalkFunctor_skyscraperObj_of_ne X x hx hy
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj M)
    exact h0.isIso h1 _

end IsolatedPoint

section Decomposition

attribute [local instance 100000] CoherentAbelian.coherentModulesAbelian

/-- The category of coherent modules has finite biproducts. It is an abbreviation, so that instance
search sees the biproducts of the abelian structure. -/
abbrev cohHasFiniteBiproducts (X : Scheme.{u}) :
    HasFiniteBiproducts (SheafOfModules.CoherentModules X.ringCatSheaf) :=
  Abelian.hasFiniteBiproducts

end Decomposition

end AlgebraicGeometry
