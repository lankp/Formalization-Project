/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute

/-!
# Global regular functions of a reduced algebraic space

Let `F` be an algebraic space over a scheme `S` of a big fppf site.  Its global regular
functions `AlgebraicGeometry.Space.globalFunctions` are the compatible families of regular
functions on its étale charts, that is the sections of the structure presheaf of the small
étale site.  This file proves the two remaining assertions of Stacks 0BGS about them when `F`
is reduced: the ring of global functions is reduced, and a global function whose vanishing
locus is all of `F` is zero.

Both come from one observation.  A surjective étale chart covers the final object of the small
étale site, so restriction of global functions to it is injective — the structure presheaf is
a sheaf, and a sheaf separates sections over a covering family.  A reduced algebraic space has
a surjective étale chart whose underlying scheme is reduced, by the very definition of
reducedness through the étale-local property of Stacks 03E6.  Restriction to that chart
therefore embeds the global functions of `F` into the global functions of a reduced scheme,
which gives reducedness, and it detects vanishing, which gives the second assertion through
`AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot`.

## Main results

* `AlgebraicGeometry.Space.injective_globalFunctions_val_of_isSurjective` and
  `AlgebraicGeometry.Space.injective_globalFunctionsChartRestriction_of_isSurjective`:
  restriction of global functions to an étale chart which is surjective on points is
  injective.

## Implementation notes

Reducedness of `F` is `AlgebraicGeometry.Space.HasEtaleLocalProperty` for reducedness of
schemes, the étale-local property of Stacks 03E6; destructuring it hands over a surjective
étale chart with reduced underlying scheme directly, so Stacks 03E8 is not needed.  The
covering fact is `AlgebraicGeometry.Space.SmallEtale.coversTop_of_isSurjective`, already
available for Stacks 03M0, and the separation it feeds is Mathlib's
`CategoryTheory.GrothendieckTopology.CoversTop.sections_ext` at the one-element index type.
The sheaf is the structure presheaf composed with the forgetful functor to types, a sheaf by
`AlgebraicGeometry.Space.isSheaf_globalSections`.

Stacks 0BGS writes the hypothesis of its last assertion as `X = V(f)`.  Two renderings of it
are given and proved equivalent in `sectionSupport_eq_empty_iff`: vanishing of
`AlgebraicGeometry.Space.sectionSupport`, the set of points of `F` at which `f` does not
vanish, and the chartwise condition that `Scheme.zeroLocus {f}` is the whole of every étale
chart.  They differ only in whether the points are read on `F` or on its charts, and
`AlgebraicGeometry.Space.surjective_pointsToScheme` matches the two.

## References

* [Stacks Project, Tag 0BGS](https://stacks.math.columbia.edu/tag/0BGS)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Restriction of global functions to a surjective étale chart -/

/-- Restriction of global regular functions to an étale chart whose structure morphism is
surjective on points is injective: the chart covers the final object of the small étale site
by `AlgebraicGeometry.Space.SmallEtale.coversTop_of_isSurjective`, and the structure presheaf
is a sheaf, so it separates sections over that covering. -/
theorem injective_globalFunctions_val_of_isSurjective (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtale B S hS F) (hV : IsSurjective B S hS V.obj.hom) :
    Function.Injective fun s : globalFunctions B S hS F => s.val (op V) := by
  intro x y hxy
  exact (SmallEtale.coversTop_of_isSurjective B S hS F hF V hV).sections_ext
    ⟨structurePresheaf B S hS F ⋙ CategoryTheory.forget CommRingCat.{u},
      (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_globalSections B S hS F)⟩
    fun _ => hxy

/-- `AlgebraicGeometry.Space.globalFunctionsChartRestriction` at an étale chart whose structure
morphism is surjective on points is injective. -/
theorem injective_globalFunctionsChartRestriction_of_isSurjective
    (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.obj)
    (hV : IsSurjective B S hS V.obj.hom) :
    Function.Injective (globalFunctionsChartRestriction B S hS X V) :=
  injective_globalFunctions_val_of_isSurjective B S hS X.obj X.property V hV

end Space

end AlgebraicGeometry

end
