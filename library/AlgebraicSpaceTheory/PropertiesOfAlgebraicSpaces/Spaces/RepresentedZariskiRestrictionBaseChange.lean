/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiRestrictionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction

/-!
# The comparison of the modules of a represented algebraic space is compatible with pullback

Let `α : W ⟶ V` be a morphism of the big fppf site over `S`, with underlying morphism of
schemes `T_α`, and let `G` be a quasi-coherent `𝒪`-module on the small étale site of the
algebraic space `h_V` represented by `V`. The comparison
`AlgebraicGeometry.Space.representedZariskiRestriction` of the modules of a represented
algebraic space with the sheaves of modules on the representing scheme carries the inverse
image of `G` along `h_α` to the Zariski inverse image along `T_α` of the comparison of `G`.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherent_representedZariskiRestriction`: the comparison of a
  quasi-coherent module is quasi-coherent, so the compatibility may be iterated.

## Implementation notes

The comparison is the restriction to the identity chart of a represented algebraic space, so
this is `AlgebraicGeometry.Space.restrictToChartBaseChangeIso` — the base change of Stacks 03M0
along Stacks 03LW — read at the identity charts of `h_W` and `h_V`, joined by `α` itself. The
commutation of the square of charts is the commutation of `h_α` with two identities.

This is the functorial half of the comparison of `AlgebraicGeometry.Scheme.Modules` of a scheme
of the site with `AlgebraicGeometry.Space.Modules` of the algebraic space it represents. The
implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/RepresentedZariskiRestriction.lean`
asked for exactly
this identification and recorded it as unavailable; it became available with
`AlgebraicGeometry.Space.restrictToChartBaseChangeIso`, which identifies the two parallel chart
restrictions and transports the represented base change across.

Quasi-coherence of `G` is used, once, by that base change; nothing else is assumed, and in
particular `α` is an arbitrary morphism of the site, not an étale or flat one.

The module universe is the universe `u` of the structure rings, which is where
`AlgebraicGeometry.Scheme.Modules` of the representing scheme and
`AlgebraicGeometry.Space.representedZariskiRestriction` both live.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The comparison of a quasi-coherent `𝒪`-module on a represented algebraic space is a
quasi-coherent sheaf of modules on the representing scheme.

This is `AlgebraicGeometry.Space.isQuasicoherent_restrictToChart` at the identity chart. -/
theorem isQuasicoherent_representedZariskiRestriction (U : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hM : M.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent
      (representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U) M) :=
  isQuasicoherent_restrictToChart B S hS (schemeSpace U) M hM (selfChart B S hS U)

end AlgebraicGeometry.Space

end
