/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# Restriction of modules to an étale chart as a functor

## Main definitions

* `AlgebraicGeometry.Space.restrictToChartFunctor`: the restriction of $𝒪_X$-modules to an étale
  chart, as a functor.
* `AlgebraicGeometry.Space.restrictToChartIso`: the restriction of an isomorphism of $𝒪_X$-modules.

## References

* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)

/-- The restriction of $𝒪_X$-modules to an étale chart, as a functor. Its value at a module is
`AlgebraicGeometry.Space.restrictToChart`. -/
noncomputable def restrictToChartFunctor (U : SmallEtale B S hS X) :
    Modules.{u, m} B S hS X hX ⥤
      SheafOfModules.{max u m} (etaleChartScheme B S hS U).ringCatSheaf := by
  let J := Opens.grothendieckTopology (etaleChartScheme B S hS U)
  letI : HasSheafify J AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m} _
  exact SheafOfModules.uliftForPresentationFunctor.{u + 1, u, u, m, u} ⋙
    SheafOfModules.forget _ ⋙
    PresheafOfModules.pushforward.{max u m} (chartRestrictionRingHom B S hS hX U) ⋙
    PresheafOfModules.sheafification.{max u m}
      (𝟙 (etaleChartScheme B S hS U).ringCatSheaf.obj)

/-- An isomorphism of $𝒪_X$-modules restricts to an isomorphism on an étale chart. -/
noncomputable def restrictToChartIso {G G' : Modules.{u, m} B S hS X hX} (e : G ≅ G')
    (U : SmallEtale B S hS X) :
    restrictToChart B S hS hX G U ≅ restrictToChart B S hS hX G' U :=
  (restrictToChartFunctor B S hS hX U).mapIso e

end AlgebraicGeometry.Space

end
