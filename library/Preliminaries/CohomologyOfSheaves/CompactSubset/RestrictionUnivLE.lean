/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/RestrictionUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.Topology.Category.TopCat.GrothendieckTopology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import Preliminaries.Categories.Abelian.InjectiveResolution.DescHomotopy
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CohomologyOfClosedMap
public import Preliminaries.CohomologyOfSheaves.CompactSubset.FlasqueSoft
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SetTheory.Cardinal.SizeBound
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# Abelian sheaves on a space with coefficients in a larger universe

Let `X` be a topological space in the universe `s`, and `t` a universe that dominates `s`. The
sheaves of abelian groups of the universe `t` on `X` form a Grothendieck abelian category, and the
inverse image along the inclusion of a subset is left exact.

## Main results

* `DCAG.Topology.isGrothendieckAbelian_sheafOpens`, `DCAG.Topology.hasExt_sheafOpens`: the category
  of sheaves is Grothendieck abelian, with `Ext`-groups in the universe `t`.
* `DCAG.Topology.preservesFiniteLimits_restrictionFunctorUnivLE`: the restriction to a subset is
  left exact.

## Implementation notes

`TopCat.Sheaf.pullback` is declared for coefficients in the universe of the space. By definition it
is Mathlib's `Functor.sheafPullback` for the functor `Opens.map f`, which has no such restriction.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

namespace DCAG.Topology

universe t s

noncomputable section

/-- Presheaves of abelian groups on a space have a sheafification, for coefficients in a universe
that dominates that of the space. -/
instance hasSheafify_opens (X : TopCat.{s}) [UnivLE.{s, t}] :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t} :=
  DCAG.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology X)

/-- The sheaves of abelian groups on a space form a Grothendieck abelian category, for coefficients
in a universe that dominates that of the space. -/
theorem isGrothendieckAbelian_sheafOpens (X : TopCat.{s}) [UnivLE.{s, t}] :
    IsGrothendieckAbelian.{t} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{t}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{t} _ _

/-- The `Ext`-groups of sheaves of abelian groups on a space lie in the universe of the
coefficients, if it dominates that of the space. -/
theorem hasExt_sheafOpens (X : TopCat.{s}) [UnivLE.{s, t}] :
    HasExt.{t} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{t}) :=
  have := isGrothendieckAbelian_sheafOpens.{t} X
  inferInstance

variable (X : TopCat.{s}) (Z : Set X)

/-- The inverse image of opens under the inclusion of a subset is a continuous functor of sites. -/
instance isContinuous_opensMap_subsetInclusion :
    (Opens.map (DCAG.subsetInclusion X Z)).IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of Z)) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map (DCAG.subsetInclusion X Z))
    (coverPreserving_opens_map (DCAG.subsetInclusion X Z))

/-- The restriction of sheaves of abelian groups to a subset is left exact, for coefficients in a
universe that dominates that of the space. -/
instance preservesFiniteLimits_restrictionFunctorUnivLE [UnivLE.{s, t}] :
    PreservesFiniteLimits ((Opens.map (DCAG.subsetInclusion X Z)).sheafPullback
      AddCommGrpCat.{t} (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of Z))) :=
  have _hX : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t} :=
    DCAG.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology X)
  have _hZ : HasSheafify (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{t} :=
    DCAG.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology (TopCat.of Z))
  preservesFiniteLimits_sheafPullbackOpensMap.{t} (DCAG.subsetInclusion X Z)

end

end DCAG.Topology

end
