/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomDifferential
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.ExteriorAlgebraGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorKoszulDga
public import Preliminaries.MoreOnAlgebra.Semilinear

/-!
# Contractions of the exterior algebra

Formulas for AxiomMath's contraction `Koszul.contraction` of the exterior algebra $\bigwedge N$
by a functional: its values on vectors and on products with a vector, the contraction by the zero
functional, and two consequences for families of vectors: a relation
$v_j a = \sum_{i<j} v_i b_i$ between vectors with a dual family of functionals is solved by
contraction, and vectors generating $N$ generate $\bigwedge N$ in positive degrees.

## Main results

* `Koszul.contraction_ι`, `Koszul.contraction_ι_mul`: the contraction of a vector and of a
  product with a vector.
* `Koszul.contraction_zero`: the contraction by the zero functional is zero.
* `Koszul.eq_ι_mul_contraction_sub_sum_of_apply_eq`: the solution of a relation
  $v_j a = \sum_{i<j} v_i b_i$.
* `Koszul.exists_eq_sum_ι_mul_of_span_eq_top`:
  $\bigwedge^{n+1} N = \sum_i v_i \bigwedge^n N$ for generators $v_i$ of $N$.

## Tags

exterior algebra, contraction, Koszul complex
-/

public section

open scoped ExteriorAlgebra

namespace Koszul

variable {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]

/-- The contraction of a vector by a functional is the value of the functional. -/
theorem contraction_ι (φ : Module.Dual S N) (x : N) :
    contraction φ (ExteriorAlgebra.ι S x) = algebraMap S (ExteriorAlgebra S N) (φ x) := by
  rw [contraction, CliffordAlgebra.contractLeft_ι]

/-- The contraction of a product $x a$ with a vector $x$ is $\varphi(x) a - x\, i_\varphi(a)$. -/
theorem contraction_ι_mul (φ : Module.Dual S N) (x : N) (a : ExteriorAlgebra S N) :
    contraction φ (ExteriorAlgebra.ι S x * a) =
      φ x • a - ExteriorAlgebra.ι S x * contraction φ a := by
  rw [contraction, CliffordAlgebra.contractLeft_ι_mul]

/-- The contraction of the exterior algebra by the zero functional is zero. -/
@[simp]
theorem contraction_zero : contraction (0 : Module.Dual S N) = 0 :=
  map_zero _

variable {r : ℕ}

/-- Let $v_1, \dots, v_r$ be vectors of $N$ with a dual family $v'_1, \dots, v'_r$ of functionals
and let $i_j$ be the contraction by $v'_j$.  In $\bigwedge N$, a relation
$v_j a = \sum_{i<j} v_i b_i$ gives $a = v_j\, i_j(a) - \sum_{i<j} v_i\, i_j(b_i)$. -/
theorem eq_ι_mul_contraction_sub_sum_of_apply_eq (v : Fin r → N) (v' : Fin r → Module.Dual S N)
    (hv : ∀ i j, v' i (v j) = if i = j then 1 else 0) (j : Fin r) (a : ExteriorAlgebra S N)
    (b : Fin r → ExteriorAlgebra S N)
    (h : ExteriorAlgebra.ι S (v j) * a = ∑ i ∈ Finset.Iio j, ExteriorAlgebra.ι S (v i) * b i) :
    a = ExteriorAlgebra.ι S (v j) * contraction (v' j) a -
      ∑ i ∈ Finset.Iio j, ExteriorAlgebra.ι S (v i) * contraction (v' j) (b i) := by
  have hsum : ∑ i ∈ Finset.Iio j, contraction (v' j) (ExteriorAlgebra.ι S (v i) * b i) =
      -∑ i ∈ Finset.Iio j, ExteriorAlgebra.ι S (v i) * contraction (v' j) (b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [contraction_ι_mul, hv, ite_eq_right (Finset.mem_Iio.1 hi).ne', zero_smul, zero_sub]
  have h' := congrArg (contraction (v' j)) h
  rw [contraction_ι_mul, hv, ite_eq_left rfl, one_smul, map_sum, hsum] at h'
  exact (sub_eq_iff_eq_add'.1 h').trans (sub_eq_add_neg _ _).symm

/-- If the vectors $v_i$ generate $N$, then $\bigwedge^{n+1} N = \sum_i v_i \bigwedge^n N$. -/
theorem exists_eq_sum_ι_mul_of_span_eq_top {ι : Type*} [Fintype ι] (v : ι → N)
    (hv : Submodule.span S (Set.range v) = ⊤) (n : ℕ) {a : ExteriorAlgebra S N}
    (ha : a ∈ ⋀[S]^(n + 1) N) :
    ∃ a' : ι → ExteriorAlgebra S N, (∀ i, a' i ∈ ⋀[S]^n N) ∧
      a = ∑ i, ExteriorAlgebra.ι S (v i) * a' i := by
  rw [← (Submodule.ext_iff.mp (ExteriorAlgebra.ιMulti_span_fixedDegree S (n + 1)))] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, rfl⟩ := hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1
      (hv ▸ Submodule.mem_top : u 0 ∈ Submodule.span S (Set.range v))
    refine ⟨fun i ↦ c i • ExteriorAlgebra.ιMulti S n (Fin.tail u),
      fun i ↦ Submodule.smul_mem _ _ (Koszul.ιMulti_mem n _), ?_⟩
    rw [Koszul.ιMulti_succ_apply, ← hc, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_mul_assoc, mul_smul_comm]
  | zero => exact ⟨0, fun i ↦ zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' + y', fun i ↦ add_mem (hx' i) (hy' i), by simp [mul_add, Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨x', hx', rfl⟩ := hx
    exact ⟨c • x', fun i ↦ Submodule.smul_mem _ _ (hx' i), by simp [Finset.smul_sum]⟩

end Koszul

namespace DividedPowers.TateResolution

variable {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]

/-- AxiomMath's grading `exteriorGrade` of the exterior algebra is the grading by exterior
powers. -/
theorem exteriorGrade_apply (m : ℕ) : exteriorGrade S N m = ⋀[S]^m N :=
  rfl

/-- The exterior algebra with the zero differential is a differential graded algebra. -/
theorem isDifferentialGradedAlgebra_exteriorGrade_zero :
    IsDifferentialGradedAlgebra (exteriorGrade S N)
      (0 : ExteriorAlgebra S N →ₗ[S] ExteriorAlgebra S N) :=
  Koszul.contraction_zero (S := S) (N := N) ▸ isDifferentialGradedAlgebra_contraction 0

end DividedPowers.TateResolution
