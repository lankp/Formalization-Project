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
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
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
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis

/-!
# The divided powers $x^{(k-1)}$

A Γ-derivation `ϑ` satisfies $\vartheta(x^{(k)})=\vartheta(x)x^{(k-1)}$ ([Avr98, Remark 6.2.2]).
This file defines the factor $x^{(k-1)}$, read as zero for $k=0$, for an element of positive even
degree and for a variable of a graded divided power polynomial algebra, and proves the Leibniz rule
for the products $x^{(k)}x^{(l)}$.

## Main definitions

* `DividedPowers.TateResolution.DividedPowerStructure.dpowPred`: the divided power $x^{(k-1)}$ of
  an element of positive even degree.
* `…GradedDividedPowerPolynomial.variablePowerPred`: the power $x_j^{(k-1)}$ of a variable.

## Main results

* `…DividedPowerStructure.dpow_mul_dpowPred_add_dpowPred_mul_dpow`: the Leibniz rule for
  $x^{(k)}x^{(l)}=\binom{k+l}{k}x^{(k+l)}$.
* `…exists_variablePower_mul_variablePower`: the same for the powers of a variable of any degree.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, derivation, Leibniz rule
-/

@[expose] public section

universe u v w

namespace DividedPowers.TateResolution

namespace DividedPowerStructure

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  (γ : DividedPowerStructure 𝒜)

/-- The divided power $x^{(k-1)}$, read as zero for $k=0$: the factor of $\vartheta(x)$ in the
value $\vartheta(x^{(k)})=\vartheta(x)x^{(k-1)}$ of a Γ-derivation at a divided power. -/
def dpowPred (k : ℕ) (x : A) : A :=
  match k with
  | 0 => 0
  | k + 1 => γ.dpow k x

/-- For `k = 0` the element `γ.dpowPred k x` is zero. -/
@[simp]
theorem dpowPred_zero (x : A) : γ.dpowPred 0 x = 0 :=
  rfl

/-- The element `γ.dpowPred (k + 1) x` is the divided power $x^{(k)}$. -/
@[simp]
theorem dpowPred_succ (k : ℕ) (x : A) : γ.dpowPred (k + 1) x = γ.dpow k x :=
  rfl

/-- For `k ≠ 0` the element `γ.dpowPred k x` is the divided power $x^{(k-1)}$. -/
theorem dpowPred_of_ne_zero {k : ℕ} (hk : k ≠ 0) (x : A) :
    γ.dpowPred k x = γ.dpow (k - 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rfl

/-- The elements `γ.dpowPred k x` of a positive even element `x` are even. -/
theorem dpowPred_mem_evenPart (k : ℕ) {x : A} (hx : x ∈ positiveEvenPart 𝒜) :
    γ.dpowPred k x ∈ evenPart 𝒜 := by
  cases k with
  | zero => exact zero_mem _
  | succ k => exact dpow_mem_evenPart 𝒜 γ k hx

/-- The Leibniz rule for the product $x^{(k)}x^{(l)}=\binom{k+l}{k}x^{(k+l)}$ of divided powers:
$x^{(k)}x^{(l-1)}+x^{(k-1)}x^{(l)}=\binom{k+l}{k}x^{(k+l-1)}$. -/
theorem dpow_mul_dpowPred_add_dpowPred_mul_dpow (k l : ℕ) {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) :
    γ.dpow k x * γ.dpowPred l x + γ.dpowPred k x * γ.dpow l x =
      ((k + l).choose k : A) * γ.dpowPred (k + l) x := by
  cases k with
  | zero => simp [hx]
  | succ k =>
    cases l with
    | zero => simp [hx]
    | succ l =>
      rw [dpowPred_succ, dpowPred_succ, ← Nat.add_assoc, dpowPred_succ, γ.dpow_mul hx,
        γ.dpow_mul hx, show k + (l + 1) = k + 1 + l by lia, ← add_mul, ← Nat.cast_add,
        Nat.choose_succ_succ' (k + 1 + l) k, Nat.add_comm]

end DividedPowerStructure

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-- The power $x_j^{(k-1)}$ of a variable, read as zero for $k=0$. -/
noncomputable def variablePowerPred (j : G.Variable) (k : ℕ) : A :=
  match k with
  | 0 => 0
  | k + 1 => G.variablePower j k

/-- For `k = 0` the element `G.variablePowerPred j k` is zero. -/
@[simp]
theorem variablePowerPred_zero (j : G.Variable) : G.variablePowerPred j 0 = 0 :=
  rfl

/-- The element `G.variablePowerPred j (k + 1)` is the power $x_j^{(k)}$. -/
@[simp]
theorem variablePowerPred_succ (j : G.Variable) (k : ℕ) :
    G.variablePowerPred j (k + 1) = G.variablePower j k :=
  rfl

/-- For a variable of even degree the powers $x_j^{(k-1)}$ are divided powers. -/
theorem variablePowerPred_of_even {j : G.Variable} (hj : Even (G.varDegree j)) (k : ℕ) :
    G.variablePowerPred j k = γ.dpowPred k (G.generator j) := by
  cases k with
  | zero => rfl
  | succ k => exact G.variablePower_of_even hj k

variable {G}

/-- The commutation of $x_j^{(k-1)}$ with a homogeneous element `b`, with the sign
$(-1)^{(k+1)|x_j||b|}$. -/
theorem variablePowerPred_mul_comm {j : G.Variable} {k : ℕ} (hk : Odd (G.varDegree j) → k ≤ 1)
    {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) : G.variablePowerPred j k * b =
      (-1 : R) ^ ((k + 1) * G.varDegree j * i) • (b * G.variablePowerPred j k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [variablePowerPred_succ, IsStrictlyGradedComm.graded_comm
      (G.variablePower_mem_grade j k fun h ↦ (Nat.le_succ k).trans (hk h)) hb]
    congr 1
    refine neg_one_pow_congr ?_
    simp only [Nat.even_mul, Nat.even_add, Nat.not_even_one, iff_false, not_not]

/-- **The Leibniz rule for the powers of a variable**: $x_j^{(k)}x_j^{(l)}$ is a multiple
$c\,x_j^{(m)}$ of a power of $x_j$, and
$c\,x_j^{(m-1)}=x_j^{(k-1)}x_j^{(l)}+(-1)^{k|x_j|^2}x_j^{(k)}x_j^{(l-1)}$. -/
theorem exists_variablePower_mul_variablePower (j : G.Variable) {k l : ℕ}
    (hk : Odd (G.varDegree j) → k ≤ 1) (hl : Odd (G.varDegree j) → l ≤ 1) :
    ∃ c m : ℕ, (Odd (G.varDegree j) → m ≤ 1) ∧
      G.variablePower j k * G.variablePower j l = c • G.variablePower j m ∧
      c • G.variablePowerPred j m = G.variablePowerPred j k * G.variablePower j l +
        (-1 : R) ^ (k * G.varDegree j * G.varDegree j) •
          (G.variablePower j k * G.variablePowerPred j l) := by
  rcases Nat.even_or_odd (G.varDegree j) with he | ho
  · have hx := G.generator_mem_positiveEvenPart he
    refine ⟨(k + l).choose k, k + l, fun h ↦ absurd he (Nat.not_even_iff_odd.2 h), ?_, ?_⟩
    · simp only [G.variablePower_of_even he, nsmul_eq_mul, γ.dpow_mul hx]
    · rw [(he.mul_left _).neg_one_pow, one_smul]
      simp only [G.variablePower_of_even he, G.variablePowerPred_of_even he, nsmul_eq_mul]
      rw [← γ.dpow_mul_dpowPred_add_dpowPred_mul_dpow k l hx, add_comm]
  · have h2 : G.generator j * G.generator j = 0 := by
      obtain ⟨d, hd⟩ := ho
      rw [← sq]
      exact IsStrictlyGradedComm.odd_sq_zero (𝒜 := 𝒜) (d := d) (hd ▸ G.generator_mem_grade j)
    have hk1 := hk ho
    have hl1 := hl ho
    interval_cases k <;> interval_cases l
    · exact ⟨1, 0, fun _ ↦ zero_le_one, by simp, by simp⟩
    · exact ⟨1, 1, fun _ ↦ le_rfl, by simp, by simp⟩
    · exact ⟨1, 1, fun _ ↦ le_rfl, by simp, by simp⟩
    · refine ⟨0, 0, fun _ ↦ zero_le_one, by simp [h2], ?_⟩
      rw [one_mul, (ho.mul ho).neg_one_pow]
      simp

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
