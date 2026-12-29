/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.EffectiveCartier.Summands

/-!
# The summands of an effective Cartier divisor on an algebraic space

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B` and let
`Z, Y ⊆ X` be closed subspaces with defining ideal sheaves `ℐ` and `𝒥`.  Following Stacks 083W,
if the product `ℐ𝒥` cuts out an effective Cartier divisor `D ⊆ X`, then `Z` and `Y` are
themselves effective Cartier divisors and `D` is the sum `Z + Y` of Stacks 083U.

## Main results

* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_left_of_sumClosedSubspaces` and
  `AlgebraicGeometry.Space.isEffectiveCartierDivisor_right_of_sumClosedSubspaces`: the two
  effectivity assertions of **Stacks 083W**.
* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_mul_chartKer_of_sumClosedSubspaces`: on the
  étale scheme chart on which the sum is formed, the product of the chart ideal sheaves of the
  two closed subspaces is an effective Cartier ideal sheaf.
* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_of_chartKer_atlasHom`: conversely, a closed
  subspace whose chart ideal sheaf on that chart is an effective Cartier ideal sheaf is an
  effective Cartier divisor.

## Implementation notes

The reduction to schemes is the equivalence of parts (1), (2) and (3) of Stacks 083C.  The sum
`Z + Y` is formed on the surjective étale scheme chart `AlgebraicGeometry.Space.atlasHom`, and
on that chart its ideal sheaf is the product of the chart ideal sheaves of `Z` and `Y` by
`AlgebraicGeometry.Space.chartKer_sumClosedSubspaces`.  Part (3) of Stacks 083C turns effective
Cartier-ness of `Z + Y` into effective Cartier-ness of that product on the chart, the
scheme-level Stacks 07ZV splits the product, and part (2) of Stacks 083C — for which the one
chart `atlasHom` suffices, being surjective — carries each factor back to `X`.

The hypothesis "`ℐ𝒥` defines `D`" is taken in the chartwise form: on every *affine* étale chart
lying over `atlasHom`, the defining ideal of `D` is the product of the defining ideals of `Z`
and `Y`.  This is how the library has to say it, because it has no construction of a closed
subspace from an ideal sheaf on `X` itself — that is the surjectivity half of Stacks 03MB, see
the section "What is not proved" of
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/ClosedSubspaceIdealBijection.lean`.
The form is not
weaker: by `AlgebraicGeometry.Space.eq_sumOfChart_of_definingIdealAt` that chartwise formula
pins `D` down among all closed subspaces of `X`, so it says exactly that `D` is the closed
subspace cut out by `ℐ𝒥`, and the identification `D = Z + Y` follows from it with no hypothesis
on `D` beyond it.

## References

* [Stacks Project, Tag 083W](https://stacks.math.columbia.edu/tag/083W)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 07ZV](https://stacks.math.columbia.edu/tag/07ZV)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
  (Z Y D : ClosedSubspaces B S hS X.1)

/-- **The sum read on the chart on which it is formed.** If the sum `Z + Y` is an effective
Cartier divisor on `X`, then on the surjective étale scheme chart
`AlgebraicGeometry.Space.atlasHom` the product of the chart ideal sheaves of `Z` and `Y` is an
effective Cartier ideal sheaf: that product is the chart ideal sheaf of the sum, and part (3)
of Stacks 083C computes the latter. -/
theorem isEffectiveCartierDivisor_mul_chartKer_of_sumClosedSubspaces
    (h : IsEffectiveCartierDivisor B S hS X (sumClosedSubspaces B S hS X Z Y)) :
    DCAG.Divisors.IsEffectiveCartierDivisor
      (chartKer B S hS X Z (atlasHom B S hS X) *
        chartKer B S hS X Y (atlasHom B S hS X)) := by
  have hchart : DCAG.Divisors.IsEffectiveCartierDivisor
      (chartKer B S hS X (sumClosedSubspaces B S hS X Z Y) (atlasHom B S hS X)) :=
    (isSchemeEffectiveCartierPullback_iff B S hS X _ _ _).1
      (hasEffectiveCartierEtalePullbacks_of_isEffectiveCartier B S hS X _ h _ _
        (isEtale_of_presheaf_etale B S hS (atlasHom_etale B S hS X)))
  rwa [chartKer_sumClosedSubspaces] at hchart

/-- **Effective Cartier-ness is read off the chart of an atlas.** A closed subspace whose chart
ideal sheaf on the surjective étale scheme chart `AlgebraicGeometry.Space.atlasHom` is an
effective Cartier ideal sheaf is an effective Cartier divisor on `X`; this is part (2) of
Stacks 083C at that one chart. -/
theorem isEffectiveCartierDivisor_of_chartKer_atlasHom
    (hZ : DCAG.Divisors.IsEffectiveCartierDivisor (chartKer B S hS X Z (atlasHom B S hS X))) :
    IsEffectiveCartierDivisor B S hS X Z :=
  isEffectiveCartierDivisor_of_hasEffectiveCartierEtaleCover B S hS X Z
    ⟨atlasObj B S hS X, atlasHom B S hS X,
      isEtale_of_presheaf_etale B S hS (atlasHom_etale B S hS X),
      sumAtlasChart_isSurjective B S hS X,
      (isSchemeEffectiveCartierPullback_iff B S hS X Z _ _).2 hZ⟩

/-- **Stacks 083W.** If the sum `Z + Y` of two closed subspaces of an algebraic space is an
effective Cartier divisor, then so is the first summand `Z`. -/
@[stacks 083W "effectivity of the first closed subspace"]
theorem isEffectiveCartierDivisor_left_of_sumClosedSubspaces
    (h : IsEffectiveCartierDivisor B S hS X (sumClosedSubspaces B S hS X Z Y)) :
    IsEffectiveCartierDivisor B S hS X Z :=
  isEffectiveCartierDivisor_of_chartKer_atlasHom B S hS X Z
    (isEffectiveCartierDivisor_left_of_mul _ _
      (isEffectiveCartierDivisor_mul_chartKer_of_sumClosedSubspaces B S hS X Z Y h))

/-- **Stacks 083W.** If the sum `Z + Y` of two closed subspaces of an algebraic space is an
effective Cartier divisor, then so is the second summand `Y`. -/
@[stacks 083W "effectivity of the second closed subspace"]
theorem isEffectiveCartierDivisor_right_of_sumClosedSubspaces
    (h : IsEffectiveCartierDivisor B S hS X (sumClosedSubspaces B S hS X Z Y)) :
    IsEffectiveCartierDivisor B S hS X Y :=
  isEffectiveCartierDivisor_of_chartKer_atlasHom B S hS X Y
    (isEffectiveCartierDivisor_right_of_mul _ _
      (isEffectiveCartierDivisor_mul_chartKer_of_sumClosedSubspaces B S hS X Z Y h))

end AlgebraicGeometry.Space

end
