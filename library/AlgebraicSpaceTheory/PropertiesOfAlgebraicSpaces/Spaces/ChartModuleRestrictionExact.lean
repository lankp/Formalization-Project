/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleRestrictionExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.LocalProperties

/-!
# Exactness and conservativity for the restrictions of a module on an algebraic space

A chartwise argument about `𝒪_F`-modules on an algebraic space `F` consumes two things about
the restriction of a module to a chart: that the restriction is exact enough to carry kernels
and cokernels along, and that a morphism which every restriction in a covering family turns
into an isomorphism was already an isomorphism.  This file supplies both, for the two
restrictions the small étale site offers, and records which half of exactness each one has.

## Main results

* `DCAG.SheafOfModules.isIso_of_isIso_overFunctor_map` — **restriction to the slices at the
  members of a family of objects covering the final object is a jointly conservative family of
  functors**, and `AlgebraicGeometry.Space.isIso_of_isIso_over_of_isSurjective` is its form for
  one étale chart of an algebraic space whose structure morphism is surjective.

## Implementation notes

### Which restriction has which half of exactness

There are two restrictions of an `𝒪_F`-module along an étale chart `U`, and they behave
differently.

*Restriction to the slice* of the small étale site at `U` is `SheafOfModules.overFunctor`.  It
is **exact**, which is `DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits`
and `...overFunctor_preservesFiniteColimits`, and by the result below it is **jointly
conservative** over a covering family.  It is the restriction along which a question about
`𝒪_F`-modules is genuinely local.  What it does not do is land in the scheme-level categories:
its target is the modules on the small étale site of `U`, not the Zariski modules
`(chartScheme U).Modules` that the scheme-level theory is stated for.

*Restriction to the scheme underlying `U`* is `AlgebraicGeometry.Space.restrictToChartScheme`,
whose target is `(chartScheme U).Modules`.  It is **left exact** — the content of this file —
but it is not right exact and should not be expected to be: forgetting the sections over
charts which are not Zariski opens makes it the pushforward along the morphism of sites
`U_étale ⟶ U_Zariski`, that is, a right adjoint.  For the same reason it is not jointly
conservative over a covering family of charts: its value at `U` sees only the Zariski opens of
`U`, while a chart over a member of a covering family need not be one of those, so bijectivity
of the sections on a covering family of charts is not what it delivers.

### Left exactness of the restriction to the chart scheme

`AlgebraicGeometry.Space.restrictToChartSchemeFunctor` is a composite of four functors, and
each of them is left exact for its own reason: the universe lift of the sections is
`SheafOfModules.uliftForPresentationFunctor_preservesFiniteLimits`, the forgetful functor to
presheaves of modules is `SheafOfModules.forgetPreservesFiniteLimits`, the pushforward is
`DCAG.PresheafOfModules.preservesFiniteLimits_pushforward` below, and Zariski sheafification
is `PresheafOfModules.instPreservesFiniteLimitsSheafification`.  The proof therefore only has
to reinstate the two sheafification instances that the definition of the functor carries
inside its body, and compose.  The forgetful functor's instances are also supplied by name:
instance search does not find Mathlib's instances on `SheafOfModules.forget` at the ring sheaf
`DCAG.SheafOfModules.Tensor.ringSheaf` of the small étale site, although they apply.

### Joint conservativity

`CategoryTheory.Sheaf.isIso_of_coversTop` is the same statement for sheaves with values in an
arbitrary category, phrased with `GrothendieckTopology.overPullback`.  Both the restriction of
a sheaf of modules to a slice and that functor are precomposition with `(Over.forget U).op` on
the underlying presheaf of abelian groups, so the two restricted morphisms are *equal*, and
the reduction is one application of `CategoryTheory.isIso_of_reflects_iso` along
`SheafOfModules.toSheaf`, which reflects isomorphisms.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂ u m

/-! ### Joint conservativity of the restrictions to the slices at a covering family -/

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}}

/-- **Restriction to the slices at the members of a family of objects which covers the final
object is a jointly conservative family of functors.**  A morphism of sheaves of modules whose
restriction to the slice at every `V i` is an isomorphism is an isomorphism.

On underlying presheaves of abelian groups the restriction to the slice at `V i` is
precomposition with `(Over.forget (V i)).op`, which is also what
`CategoryTheory.GrothendieckTopology.overPullback` is; the hypothesis therefore says exactly
that the underlying morphism of abelian sheaves becomes invertible on the covering family, and
`CategoryTheory.Sheaf.isIso_of_coversTop` concludes for it.  `SheafOfModules.toSheaf` reflects
isomorphisms, so the morphism of sheaves of modules is itself invertible. -/
theorem isIso_of_isIso_overFunctor_map {ι : Type*} {V : ι → C}
    (hV : J.CoversTop V) {A B : _root_.SheafOfModules.{w} R} (f : A ⟶ B)
    (hf : ∀ i, IsIso ((_root_.SheafOfModules.overFunctor.{w} R (V i)).map f)) : IsIso f := by
  have h : IsIso ((_root_.SheafOfModules.toSheaf.{w} R).map f) := by
    refine Sheaf.isIso_of_coversTop hV fun i => ?_
    have := hf i
    exact inferInstanceAs (IsIso ((_root_.SheafOfModules.toSheaf.{w} (R.over (V i))).map
      ((_root_.SheafOfModules.overFunctor.{w} R (V i)).map f)))
  exact isIso_of_reflects_iso f (_root_.SheafOfModules.toSheaf.{w} R)

end DCAG.SheafOfModules

end
