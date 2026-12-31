/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/UniversalPrincipalDivisor/InfinityCartier.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.UniversalPrincipalDivisor
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The infinity divisor of `ℙ¹_S` is an effective Cartier divisor

Let `S` be a scheme and `D_∞ ⊆ ℙ¹_S` the infinity divisor, the closed subscheme cut out by the
kernel ideal sheaf of the infinity section. This file proves that `D_∞` is an effective Cartier
divisor, which together with
`DCAG.Chow.lineZeroDivisor_isEffectiveCartierDivisor` completes the Cartier half of Tag 02RQ
part (3).

The zero-divisor statement does not transport to this one. The affine chart
`DCAG.Chow.affineChart` of `ℙ¹_S` is the base change of the *first* chart of the two-chart
gluing of `ℙ¹_ℤ`, and `D_∞` is the unit ideal there
(`DCAG.Chow.lineInfinityDivisor_ideal_comap_affineChart`), so that chart records nothing about
the support of `D_∞`; and there is no automorphism of `ℙ¹_ℤ` exchanging the two charts in this
development. What is needed instead is the *second* chart, and that is what this file adds:
`DCAG.Chow.affineYChart`, the base change of `AlgebraicGeometry.projectiveLineYChart` along
the terminal morphism of `S`.

Both charts of `ℙ¹_ℤ` have the same source `Spec ℤ[T]`, so the second chart of `ℙ¹_S` is an open
immersion of the *same* scheme
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOver S` with the *same* coordinate
`DCAG.Chow.affineCoordinate S`. Consequently nothing about nonzerodivisors has to be redone:
`DCAG.Chow.exists_affineOpens_isRegular_affineCoordinate` applies to the second chart
verbatim, and the only new work is the local equation of `D_∞` on it. That equation is the
computation of `DCAG.Chow.zeroDivisor_ideal_comap_affineChart` with the second chart in place
of the first, and it is available because the point `∞` of `ℙ¹_ℤ` is the origin of the second
chart exactly as `0` is the origin of the first: both are
`DCAG.Chow.integralAffineZeroSection`, read in the respective chart.

## Main definitions

* `DCAG.Chow.affineYChart`: the second affine chart `𝔸¹_S ⟶ ℙ¹_S`, the base change of the
  second chart of the two-chart gluing of `ℙ¹_ℤ`.

## Implementation notes

The chain of lemmas mirrors the first chart one for one — `DCAG.Chow.affineYChart_comp`,
`DCAG.Chow.isPullback_affineYChart`, `DCAG.Chow.isOpenImmersion_affineYChart`,
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineConstantSection_comp_affineYChart`,
`DCAG.Chow.comap_lineInfinityDivisor_affineYChart` — because
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineConstantSection` and
`DCAG.Chow.ker_ideal_top_integralAffineZeroSection` are already stated for an arbitrary point
of `𝔸¹_ℤ` and are reused unchanged.

The criterion is applied in the form
`DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen`, which asks for a
principal-on-a-nonzerodivisor presentation around *every* point of `ℙ¹_S`. Away from the second
chart there is nothing to do: the support of `D_∞` is the image of the infinity section, which
factors through that chart, so
`DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_notMem_support` applies there.

## References

* [Stacks Project, Tag 02RQ](https://stacks.math.columbia.edu/tag/02RQ)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The second affine chart of `ℙ¹_S` -/

/-- The canonical morphism `𝔸¹_S ⟶ ℙ¹_S` onto the second chart, the base change of the second
chart of the two-chart gluing of `ℙ¹_ℤ`. Its source is the same `𝔸¹_S` as that of
`DCAG.Chow.affineChart`, because both charts of `ℙ¹_ℤ` have source `Spec ℤ[T]`. -/
def affineYChart (S : Scheme.{u}) : affineLineOver S ⟶ relativeProjectiveLine S :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ projectiveLineYChart (ULift.{u} ℤ)) (by simp)

/-- The second affine chart lies over `S`. -/
@[simp]
theorem affineYChart_comp (S : Scheme.{u}) :
    affineYChart S ≫ (relativeProjectiveLine S ↘ S) = pullback.fst _ _ := by
  change affineYChart S ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- The second affine chart is the base change of the chart `𝔸¹_ℤ ⟶ ℙ¹_ℤ` with coordinate `y`
along the projection of `ℙ¹_S` to `ℙ¹_ℤ`. -/
theorem isPullback_affineYChart (S : Scheme.{u}) :
    IsPullback (affineYChart S)
      (pullback.snd (terminal.from S) (terminal.from (Spec (.of (Polynomial (ULift.{u} ℤ))))))
      (pullback.snd (terminal.from S) (terminal.from (projectiveLine (ULift.{u} ℤ))))
      (projectiveLineYChart (ULift.{u} ℤ)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst (terminal.from S)
      (terminal.from (projectiveLine (ULift.{u} ℤ)))) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  rw [show affineYChart S ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveLine (ULift.{u} ℤ))) = pullback.fst _ _ from affineYChart_comp S,
    show projectiveLineYChart (ULift.{u} ℤ) ≫ terminal.from (projectiveLine (ULift.{u} ℤ)) =
      terminal.from (Spec (.of (Polynomial (ULift.{u} ℤ)))) from terminal.hom_ext _ _]
  exact IsPullback.of_hasPullback _ _

/-- The second affine chart is an open immersion. -/
instance isOpenImmersion_affineYChart (S : Scheme.{u}) : IsOpenImmersion (affineYChart S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
    (isPullback_affineYChart S).flip inferInstance

end DCAG.Chow

end
