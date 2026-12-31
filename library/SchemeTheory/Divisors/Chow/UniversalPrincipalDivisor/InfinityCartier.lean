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
# The second affine chart of the relative projective line

## Main definitions

* `DCAG.Chow.affineYChart`: the morphism `𝔸¹_S ⟶ ℙ¹_S` onto the second chart.

## Main results

* `DCAG.Chow.isPullback_affineYChart`: it is the base change of the second chart of `ℙ¹_ℤ`.
* `DCAG.Chow.isOpenImmersion_affineYChart`: it is an open immersion.

## References

* [Stacks Project, Tag 02RQ](https://stacks.math.columbia.edu/tag/02RQ)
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
