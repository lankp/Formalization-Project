/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeFunctionField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeCurveDimension
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Integral
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The affine plane cubic `x² = y³ - a`

The intersection of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` with `D₊(T₀)` is the affine curve
`x² = y³ - a`, with `x = T₁/T₀` and `y = T₂/T₀`.  This file also shows that a regular irreducible
scheme is integral.

## Main definitions

* `DCAG.Curves.InseparableGenus.planeCubicChart`: the ring `k[x, y] ⧸ (x² - y³ + a)`.
* `DCAG.Curves.InseparableGenus.planeCubicChartEquiv`: its isomorphism with the ring of functions of
  the plane cubic on `D₊(T₀)`.

## Main results

* `AlgebraicGeometry.isIntegral_of_isRegular`: a regular irreducible scheme is integral.

## References

* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
* [Stacks Project, Tag 0569](https://stacks.math.columbia.edu/tag/0569)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.ProjectiveChart (subschemeChart chartQuotientEquiv)

universe u

/-- A regular irreducible scheme is integral: it is normal, so its local rings are domains. -/
theorem AlgebraicGeometry.isIntegral_of_isRegular {X : Scheme.{u}} [IrreducibleSpace X]
    (hX : IsRegular X) : IsIntegral X :=
  have hnormal : IsNormal X := isNormal_of_isRegular X hX
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) :=
    have := hnormal.stalk_isDomain x
    inferInstance
  have := isReduced_of_isReduced_stalk X
  isIntegral_of_irreducibleSpace_of_isReduced X

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coordinate ring `k[x, y] ⧸ (x² - y³ + a)` of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` on
`D₊(T₀)`.  An abbreviation, so that the properties of quotient rings apply. -/
@[ega "IV 6.7.5"]
abbrev planeCubicChart (k : Type u) [Field k] (a : k) : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3 + MvPolynomial.C a}

/-- The isomorphism of `k[x, y] ⧸ (x² - y³ + a)` with the ring of functions of the plane cubic
`T₁²T₀ - T₂³ + aT₀³ = 0` on `D₊(T₀)`. -/
def planeCubicChartEquiv (k : Type u) [Field k] (a : k) :
    planeCubicChart k a ≃+*
      Γ(planeCubicCurve k a, subschemeChart (planeCubicEmbedding k a) 0) :=
  (Ideal.quotEquivOfEq (by rw [dehomCoeff_planeCubic_zero])).trans
    (chartQuotientEquiv (planeCubicEmbedding k a) 0 (planeCubic k a)
      (planeCubic_mem_homogeneousSubmodule_smul k a)
      (idealOfClosedSubscheme_planeCubicEmbedding k a))

/-- The ring `k[x, y] ⧸ (x² - y³ + a)` is not zero. -/
instance nontrivial_planeCubicChart (k : Type u) [Field k] (a : k) :
    Nontrivial (planeCubicChart k a) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun h ↦ ?_
  rw [← dehomCoeff_planeCubic_zero, Ideal.span_singleton_eq_top] at h
  exact (dehomCoeff_planeCubic_ne_zero_and_not_isUnit k a (Or.inl rfl)).2 h

end DCAG.Curves.InseparableGenus

end
