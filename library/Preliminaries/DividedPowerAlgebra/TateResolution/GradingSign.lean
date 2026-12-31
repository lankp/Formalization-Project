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
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDifferential

/-!
# The grading signs of a graded algebra

For an algebra `A` graded by `ℕ`, AxiomMath's `DividedPowers.TateResolution.signRingHom 𝒜 d` is
the ring endomorphism of `A` multiplying the homogeneous elements of degree `m` by
$(-1)^{dm}$.  This file collects its rules of computation for an arbitrary exponent `d`: the
composites of two grading signs, the graded commutativity $ya=\sigma^{|y|}(a)\,y$ against an
arbitrary element `a`, and the commutation with a differential.

## Main results

* `DividedPowers.TateResolution.signRingHom_signRingHom_of_even`: the composite of the grading
  signs of exponents `a` and `b` is the grading sign of every exponent of the parity of `a + b`.
* `DividedPowers.TateResolution.mul_eq_signRingHom_mul`: graded commutativity against an
  arbitrary element.
* `DividedPowers.TateResolution.differential_signRingHom_eq`: a differential commutes with the
  grading sign of exponent `j` up to $(-1)^j$.

## Implementation notes

AxiomMath has the case of exponent one of the last statement,
`DividedPowers.TateResolution.IsGradedDerivation.map_signRingHom`, and the involutivity
`DividedPowers.TateResolution.signRingHom_involutive`.

## Tags

graded algebra, sign, graded commutativity
-/

public section

universe u w

namespace DividedPowers.TateResolution

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]

section Explicit

variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The grading signs compose according to the parity of their exponents. -/
theorem signRingHom_signRingHom_of_even {a b c : ℕ} (h : Even (a + b + c)) (x : A) :
    signRingHom 𝒜 a (signRingHom 𝒜 b x) = signRingHom 𝒜 c x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous m x =>
    rw [signRingHom_of_mem 𝒜 a m (signRingHom_mem 𝒜 b m x.2), signRingHom_of_mem 𝒜 b m x.2,
      signRingHom_of_mem 𝒜 c m x.2, smul_smul, ← pow_add]
    congr 1
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul] at h ⊢
    tauto
  | add x x' hx hx' => simp only [map_add, hx, hx']

/-- The differential commutes with the grading sign `signRingHom 𝒜 j` up to the sign
$(-1)^j$. -/
theorem differential_signRingHom_eq (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] (j : ℕ)
    (x : A) :
    d (signRingHom 𝒜 j x) = (-1 : R) ^ j • signRingHom 𝒜 j (d x) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
    cases i with
    | zero =>
      rw [signRingHom_of_mem 𝒜 j 0 x.2, map_smul,
        IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) x.2]
      simp
    | succ i =>
      rw [signRingHom_of_mem 𝒜 j (i + 1) x.2, map_smul,
        signRingHom_of_mem 𝒜 j i (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) x.2), smul_smul,
        ← pow_add, Nat.mul_succ, Nat.add_comm]
  | add x x' hx hx' => simp only [map_add, hx, hx', smul_add]

end Explicit

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

/-- The grading sign `signRingHom 𝒜 d` is the identity for even `d`. -/
theorem signRingHom_eq_self_of_even {d : ℕ} (hd : Even d) (a : A) :
    signRingHom 𝒜 d a = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    rw [signRingHom_of_mem 𝒜 d i a.2, (hd.mul_right i).neg_one_pow, one_smul]
  | add a a' ha ha' => rw [map_add, ha, ha']

/-- Every grading sign fixes the homogeneous elements of even degree. -/
theorem signRingHom_eq_self_of_mem_even (n : ℕ) {d : ℕ} (hd : Even d) {x : A} (hx : x ∈ 𝒜 d) :
    signRingHom 𝒜 n x = x := by
  rw [signRingHom_of_mem 𝒜 n d hx, (hd.mul_left n).neg_one_pow, one_smul]

/-- The grading signs satisfy `signRingHom 𝒜 j ∘ signRingHom 𝒜 (i + j) = signRingHom 𝒜 i`. -/
theorem signRingHom_signRingHom_add (i j : ℕ) (a : A) :
    signRingHom 𝒜 j (signRingHom 𝒜 (i + j) a) = signRingHom 𝒜 i a :=
  signRingHom_signRingHom_of_even 𝒜 ⟨i + j, by ring⟩ a

/-- The grading sign `signRingHom 𝒜 (i + n)` is `signRingHom 𝒜 i` for even `n`. -/
theorem signRingHom_add_of_even (i : ℕ) {n : ℕ} (hn : Even n) (a : A) :
    signRingHom 𝒜 (i + n) a = signRingHom 𝒜 i a := by
  rw [← signRingHom_signRingHom_add i n a, signRingHom_eq_self_of_even hn]

variable [IsStrictlyGradedComm 𝒜]

/-- Graded commutativity against an arbitrary element: a homogeneous element `y` of degree `e`
satisfies `y * a = signRingHom 𝒜 e a * y`. -/
theorem mul_eq_signRingHom_mul {e : ℕ} {y : A} (hy : y ∈ 𝒜 e) (a : A) :
    y * a = signRingHom 𝒜 e a * y := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    rw [signRingHom_of_mem 𝒜 e i a.2, smul_mul_assoc]
    exact IsStrictlyGradedComm.graded_comm hy a.2
  | add a a' ha ha' => rw [mul_add, map_add, add_mul, ha, ha']

end DividedPowers.TateResolution
