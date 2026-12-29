/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PseudoCoherentPullbackRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOfSize
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FlatnessOfFiniteFreeSummandsGeneral
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives

/-!
# Derived pullback along a representable morphism of algebraic spaces preserves pseudo-coherence

Let `g : X' ⟶ X` be a morphism of algebraic spaces over a scheme `S` whose underlying morphism
of presheaves is representable.  Stacks 08H4 says that the derived pullback `Lg^*` carries a
pseudo-coherent object of `D(𝒪_X)` to a pseudo-coherent object of `D(𝒪_{X'})`.  This file
proves it for such `g`.

## The argument

Base change of étale scheme charts along `g` is a continuous functor
`u : X_étale ⥤ X'_étale`, `W ↦ W ×_X X'` (Stacks 03G2, part (4)), whose images cover `X'`.
For a chart `W` of `X` write `g_W : W ×_X X' ⟶ W` for the projection, a morphism of algebraic
spaces.  The localized functor on slices is

`Mod(𝒪_X|_W) ≌ Mod(𝒪_W) --g_W^*--> Mod(𝒪_{W ×_X X'}) ≌ Mod(𝒪_{X'}|_{u(W)})`,

the two equivalences being Stacks 04M0 for the two charts, and the localization square
`(- |_W) ⋙ G_W ≅ g^* ⋙ (- |_{u(W)})` is the composition comparison of Stacks 03LU around the
cartesian square of charts.  `G_W` is not exact, but it carries a strictly perfect approximation
of `K|_W` in degrees `> m` to one when `K` is K-flat with flat terms: the approximation is read
on `W`, where its target is the pullback of `K` along the chart, again K-flat with flat terms by
Stacks 0G7E, and degreewise pullback along the morphism of small étale ringed topoi of `g_W`
preserves approximations between such complexes.  So
`AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_mapHomologicalComplex_of_approx`
applies to a K-flat resolution of a pseudo-coherent representative of `E`, and the derived
pullback of `E` is the degreewise pullback of that resolution, by Stacks 06YY.

## References

* [Stacks Project, Tag 08H4](https://stacks.math.columbia.edu/tag/08H4)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (hg : yoneda.relativelyRepresentable g.hom)

/-! ### The localized pullback is right exact and carries the unit to the unit -/

/-- Pullback of modules along a morphism of algebraic spaces is additive. -/
instance additive_modulePullback {Z Z' : AlgebraicSpaces B S hS} (k : Z' ⟶ Z) :
    (modulePullback B S hS k).Additive :=
  have := (modulePullbackAdjunction B S hS k).isLeftAdjoint
  have : PreservesBinaryBiproducts (modulePullback B S hS k) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-! ### The localized pullback preserves approximations of a K-flat complex -/

/-- Reading the slice at a chart on the chart preserves finite limits. -/
instance preservesFiniteLimits_chartModuleSliceReindex {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : PreservesFiniteLimits (chartModuleSliceReindex B S hS Z W) :=
  (chartModuleSliceEquiv_functor B S hS Z W) ▸ inferInstance

/-- Reading the slice at a chart on the chart preserves finite colimits. -/
instance preservesFiniteColimits_chartModuleSliceReindex {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : PreservesFiniteColimits (chartModuleSliceReindex B S hS Z W) :=
  (chartModuleSliceEquiv_functor B S hS Z W) ▸ inferInstance

/-- Reading the slice at a chart on the chart is additive. -/
instance additive_chartModuleSliceReindex {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : (chartModuleSliceReindex B S hS Z W).Additive :=
  have : PreservesBinaryBiproducts (chartModuleSliceReindex B S hS Z W) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The inverse of the equivalence between modules on the slice at a chart and modules on the
chart is additive. -/
instance additive_chartModuleSliceEquiv_inverse {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) : (chartModuleSliceEquiv B S hS Z W).inverse.Additive :=
  have : PreservesBinaryBiproducts (chartModuleSliceEquiv B S hS Z W).inverse :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction of modules to a chart is additive. -/
instance additive_chartModuleRestriction {Z : AlgebraicSpaces B S hS} (W : SmallEtale B S hS Z.1) :
    (chartModuleRestriction B S hS Z W).Additive :=
  additive_modulePullback B S hS (chartToSpace B S hS Z W)

/-- Restriction of modules over the structure sheaf to the slice at a chart is additive. -/
instance additive_overFunctor_structureRingSheaf {Z : AlgebraicSpaces B S hS}
    (W : SmallEtale B S hS Z.1) :
    (SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS Z) W).Additive :=
  inferInstanceAs
    (SheafOfModules.pushforward.{u} (𝟙 ((structureRingSheaf B S hS Z).over W))).Additive

end AlgebraicGeometry.Space

end
