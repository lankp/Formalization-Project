/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeFunctionField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeCurveDimension
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Integral
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The function field of the curve of [Stacks, Tag 0CD1] is `k(x)[y] ⧸ (y³ - x² - a)`

`library/SchemeTheory/AlgebraicCurves/InseparableGenusChangeCurve.lean` and
`library/SchemeTheory/AlgebraicCurves/InseparableGenusChangeCurveDimension.lean` construct the
nonsingular plane cubic `Z = Proj (k[T₀, T₁, T₂] ⧸ (F))`, `F = T₁²T₀ - T₂³ + aT₀³`, of
[Stacks, Tag 0CD1], and
`library/SchemeTheory/AlgebraicCurves/InseparableGenusChange.lean` states the purely inseparable
degree-three extension of the example as the abstract field
`DCAG.Curves.InseparableGenus.curveFunctionField k a = k(x)[y] ⧸ (y³ - x² - a)`. This file
**identifies the two**: the function field of the constructed curve *is* that field, and the
identification is the one the chart `Z ∩ D₊(T₀)` prescribes.

## Main results

* `AlgebraicGeometry.isReduced_of_isRegular` and
  `AlgebraicGeometry.isIntegral_of_isRegular`: a regular scheme is reduced, hence integral when
  irreducible. The argument — regular implies normal implies local rings are domains — was
  written out only inside a proof, in
  `StacksFrontier/AlgebraicGeometry/Variety/Curve/RegularCompactification.lean`.
* `AlgebraicGeometry.IsAffineOpen.nonempty_of_nontrivial`: an affine open whose ring of functions
  is nonzero is nonempty.

## Implementation notes

**The function field on an affine open.** No new general statement is needed for this: Mathlib's
`AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen` already says that the function
field of an integral scheme is a fraction field of the sections on *any* nonempty affine open.
What the curve needs supplied is that it is integral — it is regular, hence normal, hence has
domains for local rings — and that the chart `Z ∩ D₊(T₀)` is nonempty, which holds because its
ring of functions `k[Y₀, Y₁] ⧸ (Y₀² - Y₁³ + a)` is nonzero, the equation not being a unit.

**The algebra.** `DCAG.AdjoinRootFraction.isFractionRing_adjoinRoot` is the general statement
that adjoining a root of a monic polynomial commutes with passing to the fraction field of the
coefficient ring. The chart ring is `k[Y₀][Y₁] ⧸ (Y₁³ - (Y₀² + a))`, so over `k(Y₀) = k(x)` it
becomes `k(x)[y] ⧸ (y³ - (x² + a))`, which is a field because `x² + a` is not a cube in `k(x)` —
an `x`-degree count, and the same input that made the extension of the example degree three.
Reading `k[Y₀, Y₁]` as `k[Y₀][Y₁]` is `DCAG.Curves.InseparableGenus.bivariateEquiv` composed
with the swap of the two variables, since that equivalence puts the *first* variable outside.

## Not done here

The coordinate projection `f : Z ⟶ 𝐏¹_k` of the example is **not** used: the embedding of `k(x)`
above comes from the chart coordinate `T₁/T₀`, not from
`AlgebraicGeometry.dominantFunctionFieldMap f`. That the two agree is
`DCAG.Curves.InseparableGenus.projectionRatFuncAlgebra_eq_chartRatFuncAlgebra`, in
`StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeProjectionEmbedding.lean`, which
needs `f` read on the sections of this chart and so the whole of
`StacksFrontier/AlgebraicGeometry/ProjTwistChain/Sections.lean`.

## References

* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
* [Stacks Project, Tag 02IS](https://stacks.math.columbia.edu/tag/02IS)
* [Stacks Project, Tag 0569](https://stacks.math.columbia.edu/tag/0569)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme)
open DCAG.ProjectiveChart (dehomCoeff subschemeChart chartQuotientEquiv
  isAffineOpen_subschemeChart)

universe u

/-! ### A regular scheme is reduced, and integral when irreducible -/

/-- **A regular scheme is reduced.** A regular scheme is normal, so its local rings are domains.
-/
theorem AlgebraicGeometry.isReduced_of_isRegular {X : Scheme.{u}} (hX : IsRegular X) :
    IsReduced X := by
  have hnormal : IsNormal X := isNormal_of_isRegular X hX
  let hstalk : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    let : IsDomain (X.presheaf.stalk x) := hnormal.stalk_isDomain x
    infer_instance
  exact isReduced_of_isReduced_stalk X

/-- **An irreducible regular scheme is integral.** -/
theorem AlgebraicGeometry.isIntegral_of_isRegular {X : Scheme.{u}} [IrreducibleSpace X]
    (hX : IsRegular X) : IsIntegral X :=
  let := isReduced_of_isRegular hX
  isIntegral_of_irreducibleSpace_of_isReduced X

/-- **An affine open with a nonzero ring of functions is nonempty.** -/
theorem AlgebraicGeometry.IsAffineOpen.nonempty_of_nontrivial {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [Nontrivial Γ(X, U)] : Nonempty U := by
  obtain ⟨p⟩ : Nonempty (Spec Γ(X, U)) := inferInstance
  exact ⟨⟨hU.fromSpec.base p, hU.range_fromSpec.subset ⟨p, rfl⟩⟩⟩

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The chart of the curve on `D₊(T₀)` -/

/-- **The affine coordinate ring of the curve of [Stacks, Tag 0CD1] on `D₊(T₀)`**:
`k[Y₀, Y₁] ⧸ (Y₀² - Y₁³ + a)`, the dehomogenization of `F = T₁²T₀ - T₂³ + aT₀³` at `T₀ = 1`. -/
@[ega "IV 6.7.5"]
abbrev planeCubicChart (k : Type u) [Field k] (a : k) : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3 + MvPolynomial.C a}

/-- **The chart `Z ∩ D₊(T₀)` of the curve has `k[Y₀, Y₁] ⧸ (Y₀² - Y₁³ + a)` as its ring of
functions**, by `DCAG.ProjectiveChart.chartQuotientEquiv` at the explicit curve. -/
def planeCubicChartEquiv (k : Type u) [Field k] (a : k) :
    planeCubicChart k a ≃+*
      Γ(planeCubicCurve k a, subschemeChart (planeCubicEmbedding k a) 0) :=
  (Ideal.quotEquivOfEq (by rw [dehomCoeff_planeCubic_zero])).trans
    (chartQuotientEquiv (planeCubicEmbedding k a) 0 (planeCubic k a)
      (planeCubic_mem_homogeneousSubmodule_smul k a)
      (idealOfClosedSubscheme_planeCubicEmbedding k a))

/-- The affine equation of the curve on `D₊(T₀)` is not a unit, so the chart ring is nonzero. -/
instance nontrivial_planeCubicChart (k : Type u) [Field k] (a : k) :
    Nontrivial (planeCubicChart k a) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
  rw [← dehomCoeff_planeCubic_zero, Ideal.span_singleton_eq_top] at h
  exact (dehomCoeff_planeCubic_ne_zero_and_not_isUnit k a (Or.inl rfl)).2 h

/-- The ring of functions on the chart `Z ∩ D₊(T₀)` of the curve is nonzero. -/
instance nontrivial_sections_subschemeChart_zero (k : Type u) [Field k] (a : k) :
    Nontrivial Γ(planeCubicCurve k a, subschemeChart (planeCubicEmbedding k a) 0) :=
  (planeCubicChartEquiv k a).symm.toEquiv.nontrivial

/-- **The chart `Z ∩ D₊(T₀)` of the curve is nonempty.** -/
instance nonempty_subschemeChart_zero (k : Type u) [Field k] (a : k) :
    Nonempty (subschemeChart (planeCubicEmbedding k a) 0) :=
  (isAffineOpen_subschemeChart (planeCubicEmbedding k a) 0).nonempty_of_nontrivial

/-! ### The chart ring is `k[Y₀]` with a cube root of `Y₀² + a` adjoined -/

/-- The cubic `Y³ - (x² + a)` is irreducible over `k(x)`: `x² + a` is not a cube there, by a
degree count. -/
instance fact_irreducible_curvePolynomial (k : Type u) [Field k] (a : k) :
    Fact (Irreducible (Polynomial.X ^ 3 - Polynomial.C (RatFunc.X ^ 2 + RatFunc.C a) :
      Polynomial (RatFunc k))) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three (ratFuncX_sq_add_C_not_cube a)⟩

end DCAG.Curves.InseparableGenus

end
