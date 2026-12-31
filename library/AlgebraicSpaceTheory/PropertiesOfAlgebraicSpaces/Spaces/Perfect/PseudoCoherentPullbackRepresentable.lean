/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PseudoCoherentPullbackRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Additivity and exactness of the pullback of modules and of the restriction to charts

## Main results

* `AlgebraicGeometry.Space.instAdditiveModulePullback`: the pullback of modules along a morphism of
  algebraic spaces is additive.
* `AlgebraicGeometry.Space.preservesFiniteLimits_chartModuleSliceReindex`,
  `AlgebraicGeometry.Space.preservesFiniteColimits_chartModuleSliceReindex`: the functor from
  modules on the slice at a chart to modules on the chart is exact.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The pullback of modules along a morphism of algebraic spaces is additive. -/
instance instAdditiveModulePullback {Z Z' : AlgebraicSpaces B S hS} (k : Z' ⟶ Z) :
    (modulePullback B S hS k).Additive :=
  have := (modulePullbackAdjunction B S hS k).isLeftAdjoint
  have : PreservesBinaryBiproducts (modulePullback B S hS k) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The functor from modules on the slice at a chart to modules on the chart preserves finite
limits. -/
instance preservesFiniteLimits_chartModuleSliceReindex {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : PreservesFiniteLimits (chartModuleSliceReindex B S hS Z W) :=
  (chartModuleSliceEquiv_functor B S hS Z W) ▸ inferInstance

/-- The functor from modules on the slice at a chart to modules on the chart preserves finite
colimits. -/
instance preservesFiniteColimits_chartModuleSliceReindex {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : PreservesFiniteColimits (chartModuleSliceReindex B S hS Z W) :=
  (chartModuleSliceEquiv_functor B S hS Z W) ▸ inferInstance

/-- The functor from modules on the slice at a chart to modules on the chart is additive. -/
instance additive_chartModuleSliceReindex {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : (chartModuleSliceReindex B S hS Z W).Additive :=
  have : PreservesBinaryBiproducts (chartModuleSliceReindex B S hS Z W) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The functor from modules on a chart to modules on the slice at the chart is additive. -/
instance additive_chartModuleSliceEquiv_inverse {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : (chartModuleSliceEquiv B S hS Z W).inverse.Additive :=
  have : PreservesBinaryBiproducts (chartModuleSliceEquiv B S hS Z W).inverse :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The restriction of modules to a chart is additive. -/
instance additive_chartModuleRestriction {Z : AlgebraicSpaces B S hS} (W : SmallEtale B S hS Z.1) :
    (chartModuleRestriction B S hS Z W).Additive :=
  instAdditiveModulePullback B S hS (chartToSpace B S hS Z W)

/-- The restriction of modules to the slice at a chart is additive. -/
instance additive_overFunctor_structureRingSheaf {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) :
    (SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS Z) W).Additive :=
  inferInstanceAs
    (SheafOfModules.pushforward.{u} (𝟙 ((structureRingSheaf B S hS Z).over W))).Additive

end AlgebraicGeometry.Space
