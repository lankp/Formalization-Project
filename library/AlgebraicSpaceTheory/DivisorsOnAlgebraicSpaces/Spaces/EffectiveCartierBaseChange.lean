/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor

/-!
# Base change of a relative effective Cartier divisor on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` and let `D ⊆ X` be a
closed subspace which is an effective Cartier divisor and whose structure morphism `D ⟶ Y` is
flat — in the terminology of Stacks 0EPP, a *relative* effective Cartier divisor.  Then for
every morphism `g : Y' ⟶ Y` the inverse image of `D` in the fibre product `X' = Y' ×_Y X` is
again an effective Cartier divisor, that is, the pullback of `D` along the projection
`g' : X' ⟶ X` is defined in the sense of Stacks 083Y.

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_comap_of_isPullback`: the scheme case Stacks
  056Q read on an arbitrary cartesian square rather than on the chosen fibre product.

## Implementation notes

Stacks 0EPN states the base change `g : Y' ⟶ Y` as a morphism of schemes; here `g` is an
arbitrary morphism of algebraic spaces. Likewise the fibre product `X' = Y' ×_Y X` and its
projection `g' : X' ⟶ X` are an arbitrary cartesian square; the chosen fibre product
`AlgebraicGeometry.AlgebraicSpaces.fiberProduct` with its square
`AlgebraicGeometry.Space.AlgebraicSpaces.isPullback_fiberProduct` is one instance.

## References

* [Stacks Project, Tag 0EPN](https://stacks.math.columbia.edu/tag/0EPN)
* [Stacks Project, Tag 056Q](https://stacks.math.columbia.edu/tag/056Q)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 083Y](https://stacks.math.columbia.edu/tag/083Y)
* [Stacks Project, Tag 02X1](https://stacks.math.columbia.edu/tag/02X1)
* [Stacks Project, Tag 0EPP](https://stacks.math.columbia.edu/tag/0EPP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **The scheme case of base change of a relative effective Cartier divisor, on an arbitrary
cartesian square.**  If `I` is an effective Cartier ideal sheaf on `X` whose closed subscheme is
flat over `Y`, then its inverse image along the projection `p : W ⟶ X` of any fibre product of
`f : X ⟶ Y` and `g : Z ⟶ Y` is an effective Cartier ideal sheaf.  This is Stacks 056Q read on a
cartesian square instead of on `pullback g f`. -/
@[ega "IV 21.15.9" "partial"]
theorem isEffectiveCartierDivisor_comap_of_isPullback
    {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) {p : W ⟶ X} {q : W ⟶ Z}
    (hsq : IsPullback q p g f) (I : X.IdealSheafData)
    (hI : DCAG.Divisors.IsEffectiveCartierDivisor I)
    [Flat (I.subschemeι ≫ f)] :
    DCAG.Divisors.IsEffectiveCartierDivisor (I.comap p) := by
  have hJ : DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (pullback.snd g f)) :=
    isEffectiveCartierDivisor_comap_pullback f g I hI
  have hcomap : (I.comap (pullback.snd g f)).comap hsq.isoPullback.hom = I.comap p := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq.isoPullback_hom_snd]
  rw [← hcomap]
  exact DCAG.Divisors.isPullbackDefined_of_flat hsq.isoPullback.hom _ hJ

end AlgebraicGeometry

end
