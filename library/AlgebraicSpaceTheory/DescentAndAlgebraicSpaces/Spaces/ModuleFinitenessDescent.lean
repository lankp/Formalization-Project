/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFinitenessDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import SchemeTheory.PropertiesOfSchemes.LocallyProjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteriaRepresentable03ZQ
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FpqcCoverings

/-!
# Descent of finiteness properties of modules on algebraic spaces

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B` and let `F` be
an `𝒪_X`-module on the small étale site of `X`.  Finite presentation of `F` descends along an
fpqc covering of `X`, and for a finite morphism `f : X ⟶ Y` the module `F` is of finite type,
respectively of finite presentation, exactly when its direct image is.

## Main definitions

* `AlgebraicGeometry.Space.baseChangeChart` is the base change `V ×_Y X` of an étale scheme
  chart `V` of `Y` along a representable morphism `X ⟶ Y`, an étale scheme chart of `X`.
* `AlgebraicGeometry.Space.ChartFinitePresentationDescent` is Stacks 05B0 for the étale scheme
  charts of `X`: descent of finite presentation along the fpqc covering of a chart produced
  from an fpqc covering of `X` by base change and refinement by scheme atlases.

## Main results

* `AlgebraicGeometry.Space.isSurjective_smallBaseChange_obj_hom`: the base change of an étale
  scheme chart which is surjective on points is surjective on points.

The three tags are registered elsewhere, on the statements that assume quasi-coherence of the
module, as the source does, and prove these three hypotheses outright:
`AlgebraicGeometry.Space.isFinitePresentation_of_pullback_fpqc` for Stacks 060V,
`isFiniteType_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite` for Stacks 060Z and
`isFinitePresentation_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite` for Stacks 0610.

## Implementation notes

The direct image of modules along a finite — hence representable — morphism is taken to be
`AlgebraicGeometry.Space.smallBaseChangeModulePushforward`, the direct image along the
base-change functor of étale scheme charts of Stacks 03G2, part (4) with the structure map
`AlgebraicGeometry.Space.smallBaseChangeSharp`.  That is the functor for which the identity
`f'_*(F|_U) = (f_*F)|_V` of Stacks 04CF holds as an *equality* of functors,
`AlgebraicGeometry.Space.overFunctor_comp_smallBaseChangeModulePushforward`; its comparison
with `AlgebraicGeometry.Space.modulePushforward`, the direct image of Stacks 03LU, is not
supplied in this development.

Each of the three statements in this file takes one hypothesis, in each case the case of schemes
that the source cites: Stacks 05B0 for Stacks 060V, Stacks 05B3 for Stacks 060Z and Stacks 05B4
for Stacks 0610.  In each case the hypothesis is that statement at a *chart*, with chart-level
premises only: for Stacks 060V the fpqc covering of the chart scheme that base change produces
and finite presentation of the modules on its members, for Stacks 060Z and Stacks 0610 the
equivalence at the base change of `f` to the chart.  None of the three is the conclusion of its
own tag in another reading.  The case of schemes is available on the *Zariski* site of a scheme
(`AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover`,
`AlgebraicGeometry.isFiniteType_iff_pushforward_isFiniteType` and
`AlgebraicGeometry.isFinitePresentation_iff_pushforward_isFinitePresentation`), while the étale
localization below produces it on the slices of the small étale sites, which by Stacks 04M0 are
the small étale sites of the chart schemes — `reindexRing_chartLocalizationEquivalence` matches
the two structure sheaves.  Translating between the two readings is the clause of Stacks 05VG
for Stacks 03DL (5) and (7) at the small étale site of a scheme, equivalently Stacks 03DX; of
Stacks 05VG only the seven global clauses are available, and
the local ones only behind an equivalence of ringed topoi,
`DCAG.Sheaves.LocalTypeComparison.isFlat_iff`, which the comparison of Stacks 03DX is not.

What the three proofs supply is the étale localization: the finiteness conditions are tested on
the étale charts of the space by the criteria of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleFinitenessEtaleChart.lean`, a
surjective étale
chart of the source of a finite morphism is produced from one of its target by base change, and
an fpqc covering of the space is carried to one of a chart by
`AlgebraicGeometry.Space.exists_chart_fpqc_refinement`, which pulls it back along the chart and
refines it by scheme atlases (Stacks 0419 for the members that are schemes).

The étale charts are written as objects of `AlgebraicGeometry.Space.smallEtaleRingedSite`
rather than of `AlgebraicGeometry.Space.SmallEtale`, to which that category is definitionally
equal, because that is the spelling at which the slice of the site and its structure sheaf are
found by instance search; the same convention is used in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleFinitenessEtaleChart.lean`.

The module sections live in the universe `u` of the schemes, as they do for
`AlgebraicGeometry.Space.modulePushforward` and for the chart criteria.

## References

* [Stacks Project, Tag 060V](https://stacks.math.columbia.edu/tag/060V)
* [Stacks Project, Tag 060Z](https://stacks.math.columbia.edu/tag/060Z)
* [Stacks Project, Tag 0610](https://stacks.math.columbia.edu/tag/0610)
* [Stacks Project, Tag 04CF](https://stacks.math.columbia.edu/tag/04CF)
* [Stacks Project, Tag 0419](https://stacks.math.columbia.edu/tag/0419)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A finite morphism of algebraic spaces is representable. -/
theorem relativelyRepresentable_hom_of_isFinite {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsFinite B S hS f.hom) : yoneda.relativelyRepresentable f.hom :=
  relativelyRepresentable_of_isFinite B S hS X.2.isSheaf Y.2.isSheaf hf

/-- The base change `V ×_Y X` of an étale scheme chart `V` of `Y` along a representable
morphism `f : X ⟶ Y` of algebraic spaces, as an étale scheme chart of `X`. -/
noncomputable abbrev baseChangeChart {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallEtaleRingedSite B S hS X.1 X.2).C :=
  (smallBaseChange B S hS f hrep).obj V

/-- The base change along a representable morphism of an étale scheme chart which is surjective
on points is again surjective on points. -/
theorem isSurjective_smallBaseChange_obj_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsSurjective B S hS V.1.hom) :
    IsSurjective B S hS (baseChangeChart B S hS f hrep V).1.hom := by
  intro z
  obtain ⟨x, hx⟩ := hV (pointsMap B S hS X.1 f.hom z)
  obtain ⟨w, hw, -⟩ :=
    exists_point_of_isPullback_presheaf B S hS (hrep.isPullback V.1.hom) z x hx.symm
  exact ⟨w, hw⟩

end AlgebraicGeometry.Space

end
