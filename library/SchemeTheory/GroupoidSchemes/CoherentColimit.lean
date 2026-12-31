/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/CoherentColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.SitesAndSheaves.Simplicial.ZariskiSliceComponentModule
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Simplicial.SliceSite
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.ColimitsHigherDirect.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Descent.RingUniverseLift
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic

/-!
# Coherent modules and isomorphisms

A module on a locally Noetherian scheme isomorphic to a coherent module is coherent.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isCoherent_of_iso`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v₂ w w₂ u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### Transport of coherence along an isomorphism -/

/-- Coherence of a module on a locally Noetherian scheme is invariant under isomorphism. -/
theorem isCoherent_of_iso {X : Scheme.{u}} [IsLocallyNoetherian X] {F H : X.Modules}
    (e : F ≅ H) (hF : F.IsCoherent) : H.IsCoherent := by
  refine ((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X H).out 3 1).mp ?_
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e
    (((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X F).out 1 3).mp hF)

end AlgebraicGeometry.GroupoidScheme

end
