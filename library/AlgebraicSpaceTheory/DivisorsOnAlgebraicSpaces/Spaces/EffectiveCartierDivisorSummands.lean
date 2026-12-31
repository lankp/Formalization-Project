/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumPullback
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import SchemeTheory.Divisors.EffectiveCartier.Summands

/-!
# The summands of an effective Cartier divisor on an algebraic space

If the sum `Z + Y` of two closed subspaces of an algebraic space is an effective Cartier divisor,
then `Z` and `Y` are effective Cartier divisors.

## Main results

* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_left_of_sumClosedSubspaces` and
  `AlgebraicGeometry.Space.isEffectiveCartierDivisor_right_of_sumClosedSubspaces`: this statement
  for `Z` and for `Y`.

## References

* [Stacks Project, Tag 083W](https://stacks.math.columbia.edu/tag/083W)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 07ZV](https://stacks.math.columbia.edu/tag/07ZV)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
  (Z Y : ClosedSubspaces B S hS X.1)

/-- If `Z + Y` is an effective Cartier divisor, the product of the ideal sheaves of `Z` and `Y` on
the chart `atlasHom` is an effective Cartier ideal sheaf. -/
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

/-- A closed subspace is an effective Cartier divisor if its ideal sheaf on the chart `atlasHom` is
an effective Cartier ideal sheaf. -/
theorem isEffectiveCartierDivisor_of_chartKer_atlasHom
    (hZ : DCAG.Divisors.IsEffectiveCartierDivisor (chartKer B S hS X Z (atlasHom B S hS X))) :
    IsEffectiveCartierDivisor B S hS X Z :=
  isEffectiveCartierDivisor_of_hasEffectiveCartierEtaleCover B S hS X Z
    ⟨atlasObj B S hS X, atlasHom B S hS X,
      isEtale_of_presheaf_etale B S hS (atlasHom_etale B S hS X),
      sumAtlasChart_isSurjective B S hS X,
      (isSchemeEffectiveCartierPullback_iff B S hS X Z _ _).2 hZ⟩

/-- If the sum `Z + Y` of two closed subspaces is an effective Cartier divisor, so is `Z`. -/
@[stacks 083W "effectivity of the first closed subspace"]
theorem isEffectiveCartierDivisor_left_of_sumClosedSubspaces
    (h : IsEffectiveCartierDivisor B S hS X (sumClosedSubspaces B S hS X Z Y)) :
    IsEffectiveCartierDivisor B S hS X Z :=
  isEffectiveCartierDivisor_of_chartKer_atlasHom B S hS X Z
    (isEffectiveCartierDivisor_left_of_mul _ _
      (isEffectiveCartierDivisor_mul_chartKer_of_sumClosedSubspaces B S hS X Z Y h))

/-- If the sum `Z + Y` of two closed subspaces is an effective Cartier divisor, so is `Y`. -/
@[stacks 083W "effectivity of the second closed subspace"]
theorem isEffectiveCartierDivisor_right_of_sumClosedSubspaces
    (h : IsEffectiveCartierDivisor B S hS X (sumClosedSubspaces B S hS X Z Y)) :
    IsEffectiveCartierDivisor B S hS X Y :=
  isEffectiveCartierDivisor_of_chartKer_atlasHom B S hS X Y
    (isEffectiveCartierDivisor_right_of_mul _ _
      (isEffectiveCartierDivisor_mul_chartKer_of_sumClosedSubspaces B S hS X Z Y h))

end AlgebraicGeometry.Space

end
