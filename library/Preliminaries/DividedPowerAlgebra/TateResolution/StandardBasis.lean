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
public import Preliminaries.Combinatorics.FinsuppFilterLT
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis

/-!
# The standard basis of a graded divided power polynomial algebra

The normal Γ-monomials $x_1^{(i_1)}\cdots x_q^{(i_q)}$, $x_1<\cdots<x_q$, form the standard basis of
$P\langle X\rangle$ over `P` (AxiomMath's `…GradedDividedPowerPolynomial.gradeEquiv`, in each
degree).  This file gives the coordinates in this basis, and splits a normal monomial into its parts
below, at and above a variable.

## Main definitions

* `…GradedDividedPowerPolynomial.standardCoeffs`: the coordinates in the standard basis.

## Main results

* `…standardCoeffs_monomial_mul`: the coordinates of $x^{(\nu)}\cdot p$.
* `…monomial_eq_filter_mul`, `…monomial_mul_variablePower_mul_monomial`: a normal monomial is the
  product of its parts below, at and above a variable.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.1.

## Tags

divided powers, normal monomial, standard basis
-/

@[expose] public section

universe u v w

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} {G : GradedDividedPowerPolynomial 𝒜 γ ι}
  [LinearOrder G.Variable] {j l : G.Variable}

omit [LinearOrder G.Variable] in
variable (G) in
include G in
/-- The coefficients are central in `P⟨X⟩`. -/
theorem coefficient_mul_comm (p : P) (a : A) : ι p * a = a * ι p :=
  evenPart_mul_comm 𝒜 (Submodule.mem_iSup_of_mem 0 (by simpa using G.coefficient_mem p)) a

/-! ### The parts of a normal monomial below, at and above a variable -/

/-- Multiplying a monomial by a power of a variable smaller than its support adjoins that
variable. -/
theorem monomial_single_add {ν : G.Variable →₀ ℕ} (hν : ∀ i ∈ ν.support, j < i) (k : ℕ) :
    G.monomial (Finsupp.single j k + ν) = G.variablePower j k * G.monomial ν := by
  rw [add_comm, variablePower_mul_monomial hν]

/-- A normal monomial is the product of its parts below, at and above a variable. -/
theorem monomial_eq_filter_mul (H : G.Variable →₀ ℕ) (j : G.Variable) :
    G.monomial H = G.monomial (H.filter (· < j)) * G.variablePower j (H j) *
      G.monomial (H.filter (j < ·)) := by
  induction H using Finsupp.induction_on_min with
  | zero => simp [Finsupp.filter_zero]
  | single_add l k ν hν hk ih =>
    have hνl : ν l = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν l hm).false
    rcases lt_or_ge l j with hlj | hjl
    · have hf : ∀ i ∈ (ν.filter (· < j)).support, l < i := fun i hi ↦
        hν i (Finsupp.mem_support_iff.2 fun h0 ↦ Finsupp.mem_support_iff.1 hi (by
          rw [Finsupp.filter_apply, h0, ite_self]))
      rw [Finsupp.filter_gt_single_add hlj.le, Finsupp.filter_add,
        Finsupp.filter_single_of_pos (· < j) hlj, monomial_single_add hf,
        monomial_single_add hν, ih, Finsupp.add_apply, Finsupp.single_eq_of_ne hlj.ne', zero_add]
      simp only [mul_assoc]
    · have hlow : (Finsupp.single l k + ν).filter (· < j) = 0 := by
        refine (Finsupp.filter_eq_zero_iff _ _).2 fun i hi ↦ ?_
        have hil := hi.trans_le hjl
        have : ν i = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν i hm).not_gt hil
        simp [this, Finsupp.single_eq_of_ne hil.ne]
      rw [hlow, monomial_zero, one_mul]
      rcases hjl.eq_or_lt with rfl | hlt
      · rw [Finsupp.filter_gt_single_add le_rfl, (Finsupp.filter_eq_self_iff _ _).2 fun i hi ↦
          hν i (Finsupp.mem_support_iff.2 hi), monomial_single_add hν, Finsupp.add_apply, hνl]
        simp
      · have hj : ν j = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν j hm).not_gt hlt
        rw [(Finsupp.filter_eq_self_iff _ _).2 fun i hi ↦ ?_, Finsupp.add_apply, hj,
          Finsupp.single_eq_of_ne hlt.ne, add_zero, variablePower_zero, one_mul]
        by_contra hji
        have hil := (not_lt.1 hji).trans_lt hlt
        have : ν i = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν i hm).not_gt hil
        simp [this, Finsupp.single_eq_of_ne hil.ne] at hi

/-- The product of a normal monomial in variables below `x_j`, a power of `x_j` and a normal
monomial in variables above `x_j` is a normal monomial. -/
theorem monomial_mul_variablePower_mul_monomial {β δ : G.Variable →₀ ℕ}
    (hβ : ∀ i ∈ β.support, i < j) (hδ : ∀ i ∈ δ.support, j < i) (k : ℕ) :
    G.monomial β * G.variablePower j k * G.monomial δ =
      G.monomial (β + Finsupp.single j k + δ) := by
  have hβj : β j = 0 := Finsupp.notMem_support_iff.1 fun h ↦ (hβ j h).false
  have hδj : δ j = 0 := Finsupp.notMem_support_iff.1 fun h ↦ (hδ j h).false
  rw [monomial_eq_filter_mul (β + Finsupp.single j k + δ) j, Finsupp.filter_lt_add_single_add hβ hδ,
    Finsupp.filter_gt_add_single_add hβ hδ]
  simp [hβj, hδj]

omit [LinearOrder G.Variable] in
/-- The weight of a sum of exponent vectors is the sum of the weights. -/
theorem weight_add (ν μ : G.Variable →₀ ℕ) : G.weight (ν + μ) = G.weight ν + G.weight μ :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) fun _ _ _ ↦ Nat.add_mul _ _ _

/-- The weight of an exponent vector is the sum of the weights of its parts below, at and above a
variable. -/
theorem weight_eq_filter_add (ν : G.Variable →₀ ℕ) (j : G.Variable) :
    G.weight ν = G.weight (ν.filter (· < j)) + ν j * G.varDegree j +
      G.weight (ν.filter (j < ·)) := by
  have h : G.weight (Finsupp.single j (ν j)) = ν j * G.varDegree j :=
    Finsupp.sum_single_index (Nat.zero_mul _)
  rw [← h, ← weight_add, ← weight_add, Finsupp.filter_lt_add_single_add_filter_gt]

omit [LinearOrder G.Variable] in
/-- A part of an admissible exponent vector is admissible. -/
theorem IsAdmissible.filter {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν)
    (q : G.Variable → Prop) [DecidablePred q] : G.IsAdmissible (ν.filter q) := fun i hi ↦ by
  rw [Finsupp.filter_apply]
  split_ifs
  exacts [hν i hi, zero_le_one]

/-! ### The coordinates in the standard basis -/

variable (G) in
/-- **The coordinates in the standard basis**: the linear map sending
$\sum_\nu x^{(\nu)}\cdot p_\nu$, over the normal Γ-monomials $x^{(\nu)}$, to the family of the
coefficients $p_\nu$. -/
noncomputable def standardCoeffs : A →ₗ[R] ((G.Variable →₀ ℕ) →₀ P) :=
  (DirectSum.toModule R ℕ ((G.Variable →₀ ℕ) →₀ P) fun n ↦ (G.monomialCoeff n).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (G.gradeExpansion_bijective n)).symm.toLinearMap) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- The coordinates of a combination of normal monomials of the same degree are its
coefficients. -/
theorem standardCoeffs_monomialSumMap {n : ℕ} {c : (G.Variable →₀ ℕ) →₀ P}
    (hc : ∀ ν ∈ c.support, ν ∈ G.monomialSet n) : G.standardCoeffs (G.monomialSumMap c) = c := by
  have hm : G.monomialSumMap c ∈ 𝒜 n := monomialSumMap_mem_grade hc
  have hc' : c ∈ G.monomialCoeff n := (Finsupp.mem_supported R c).2 fun ν hν ↦ hc ν hν
  have hs : (LinearEquiv.ofBijective _ (G.gradeExpansion_bijective n)).symm
      ⟨G.monomialSumMap c, hm⟩ = ⟨c, hc'⟩ := (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  rw [standardCoeffs, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hm]
  exact (DirectSum.toModule_lof R n _).trans (congrArg Subtype.val hs)

/-- The coordinates of $x^{(\nu)}\cdot p$, for a normal monomial $x^{(\nu)}$. -/
theorem standardCoeffs_monomial_mul {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν) (p : P) :
    G.standardCoeffs (G.monomial ν * ι p) = Finsupp.single ν p := by
  rw [← monomialSumMap_single]
  refine standardCoeffs_monomialSumMap (n := G.weight ν) fun μ hμ ↦ ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)]
  exact ⟨hν, rfl⟩

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
