/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AcyclicClosure
public import Preliminaries.DividedPowerAlgebra.TateResolution.StageAdjoin
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.AcyclicClosureBettiNumber

/-!
# Acyclic closures of the residue field are minimal

Let `R` be a local ring with residue field `k`.  A Tate resolution $R\langle X\rangle$ of `k` is an
acyclic closure if and only if its complex of Γ-indecomposables is minimal.  Hence an acyclic
closure is a minimal resolution of `k`, its normal Γ-monomials count the Betti numbers of `k`, and
it has finitely many variables if `R` is Noetherian and the Betti numbers of `k` have polynomial
growth.

## Main results

* `…Resolution.mem_degreeStage_iff`: $R\langle X_{\leq n}\rangle$ is the union of the stages on
  finitely many variables of degree at most `n`.
* `…Resolution.isAcyclicClosure_iff_variableCoeffs_eq_zero`: acyclic closures of `k` are the Tate
  resolutions with minimal complex of Γ-indecomposables.
* `…Resolution.IsAcyclicClosure.differential_mem_maximalIdeal_smul_top`: an acyclic closure of `k`
  is a minimal resolution.
* `…Resolution.IsAcyclicClosure.finite_of_hasPolynomialGrowth`: under polynomial growth an acyclic
  closure has finitely many variables.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Sections 6.3 and 7.1.
* [Gul80] T. H. Gulliksen, *On the deviations of a local ring*, Theorem 2.3.

## Tags

acyclic closure, Tate resolution, Betti number, polynomial growth
-/

public section

universe u v w

open IsLocalRing

namespace DividedPowers.TateResolution.Resolution

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict
  Resolution.dga Resolution.compatible

section General

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]
  {φ : MvPolynomial σ R →ₐ[R] S} (T : Resolution R S σ φ)

/-- An element lies in $R\langle X_{\leq n}\rangle$ if and only if it lies in the stage on finitely
many variables of degree at most `n`. -/
theorem mem_degreeStage_iff {n : ℕ} {x : T.A} :
    x ∈ T.degreeStage n ↔ ∃ V : Finset T.polynomial.Variable,
      (∀ i ∈ V, T.polynomial.varDegree i ≤ n) ∧ x ∈ T.polynomial.stage V := by
  rw [show T.degreeStage n = Algebra.adjoin R (Set.range T.coefficient ∪
      {y | ∃ i ∈ {i : T.polynomial.Variable | T.polynomial.varDegree i ≤ n},
        y = T.polynomial.generator i ∨ ∃ k, y = T.gamma.dpow k (T.polynomial.generator i)}) from ?_]
  · exact T.polynomial.mem_adjoin_iff_exists_mem_stage _
  · rw [degreeStage]
    congr 2
    ext y
    exact ⟨fun ⟨m, i, h⟩ ↦ ⟨⟨m, i⟩, h⟩, fun ⟨⟨m, i⟩, h⟩ ↦ ⟨m, i, h⟩⟩

private theorem exists_finsuppSum_add {n : ℕ} (i : T.polynomialIndices n) {v v' : T.A}
    (hv : ∃ c : T.polynomialIndices n →₀ MvPolynomial σ R, i ∉ c.support ∧
      v = c.sum fun j p ↦ T.coefficient p * T.differential (T.generator n j))
    (hv' : ∃ c : T.polynomialIndices n →₀ MvPolynomial σ R, i ∉ c.support ∧
      v' = c.sum fun j p ↦ T.coefficient p * T.differential (T.generator n j)) :
    ∃ c : T.polynomialIndices n →₀ MvPolynomial σ R, i ∉ c.support ∧
      v + v' = c.sum fun j p ↦ T.coefficient p * T.differential (T.generator n j) := by
  classical
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨c', hc', rfl⟩ := hv'
  refine ⟨c + c', ?_, (Finsupp.sum_add_index' (by simp) (by simp [add_mul])).symm⟩
  rw [Finsupp.notMem_support_iff] at hc hc' ⊢
  simp [hc, hc']

private theorem exists_finsuppSum_of_mem_span {n : ℕ} (i : T.polynomialIndices n)
    (p : MvPolynomial σ R) {b : T.A}
    (hb : b ∈ Submodule.span R ((fun j ↦ T.differential (T.generator n j)) '' {i}ᶜ)) :
    ∃ c : T.polynomialIndices n →₀ MvPolynomial σ R, i ∉ c.support ∧
      T.coefficient p * b =
        c.sum fun j p ↦ T.coefficient p * T.differential (T.generator n j) := by
  classical
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j, hj, rfl⟩ := hb
    refine ⟨Finsupp.single j p, fun h ↦ hj ?_, by simp⟩
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm
  | zero => exact ⟨0, by simp, by simp⟩
  | add b b' _ _ hb hb' =>
    rw [mul_add]
    exact T.exists_finsuppSum_add i hb hb'
  | smul r b _ hb =>
    obtain ⟨c, hc, hb⟩ := hb
    refine ⟨r • c, fun h ↦ hc (Finsupp.support_smul h), ?_⟩
    rw [mul_smul_comm, hb, Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp

/-- The combinations, with coefficients of degree `0`, of the boundaries of the variables of degree
`n + 1` other than the `i`-th one are the finite sums $\sum_{j\neq i} c_j\,\partial x_j$ with
polynomials $c_j$. -/
theorem mem_grade_zero_mul_span_iff {n : ℕ} (i : T.polynomialIndices n) {v : T.A} :
    v ∈ T.grade 0 * Submodule.span R ((fun j ↦ T.differential (T.generator n j)) '' {i}ᶜ) ↔
      ∃ c : T.polynomialIndices n →₀ MvPolynomial σ R, i ∉ c.support ∧
        v = c.sum fun j p ↦ T.coefficient p * T.differential (T.generator n j) := by
  constructor
  · intro hv
    induction hv using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨p, rfl⟩ := (T.degree_zero a).1 ha
      exact T.exists_finsuppSum_of_mem_span i p hb
    | add x _ y _ hx hy => exact T.exists_finsuppSum_add i hx hy
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.mul_mem_mul (T.polynomial.coefficient_mem _)
      (Submodule.subset_span ⟨j, fun h ↦ hc ?_, rfl⟩)
    exact (Set.mem_singleton_iff.1 h) ▸ hj

/-- A resolution is an acyclic closure if and only if no boundary $\partial x_j$ is a combination of
the boundaries of other variables of the same degree up to a boundary of the subalgebra on the
variables of smaller degree. -/
theorem isAcyclicClosure_iff_forall_ne_sum_add :
    T.IsAcyclicClosure ↔ ∀ (j : T.polynomial.Variable) (S : Finset T.polynomial.Variable)
      (c : T.polynomial.Variable → MvPolynomial σ R) (y : T.A),
      (∀ i ∈ S, i ≠ j ∧ T.polynomial.varDegree i = T.polynomial.varDegree j) →
      y ∈ T.grade (T.polynomial.varDegree j) →
      (∃ V : Finset T.polynomial.Variable,
        (∀ i ∈ V, T.polynomial.varDegree i < T.polynomial.varDegree j) ∧ y ∈ T.polynomial.stage V) →
      T.differential (T.polynomial.generator j) ≠
        (∑ i ∈ S, T.coefficient (c i) * T.differential (T.polynomial.generator i)) +
          T.differential y := by
  constructor
  · rintro H ⟨n, i⟩ S c y hS hy ⟨V, hV, hyV⟩ h
    refine H n i (h ▸ ?_)
    rw [add_comm (∑ _ ∈ S, _)]
    refine Submodule.add_mem_sup ⟨y, ⟨T.mem_degreeStage_iff.2
      ⟨V, fun k hk ↦ Nat.lt_succ_iff.1 (hV k hk), hyV⟩, hy⟩, rfl⟩ (Submodule.sum_mem _ ?_)
    rintro ⟨m, k⟩ hk
    obtain ⟨hne, hdeg⟩ := hS _ hk
    obtain rfl : m = n := Nat.succ_injective hdeg
    refine Submodule.mul_mem_mul (T.polynomial.coefficient_mem _)
      (Submodule.subset_span ⟨k, ?_, rfl⟩)
    rintro rfl
    exact hne rfl
  · intro H n i h
    obtain ⟨_, ⟨y, ⟨hyn, hy⟩, rfl⟩, v, hv, h⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, hc, rfl⟩ := (T.mem_grade_zero_mul_span_iff i).1 hv
    obtain ⟨V, hV, hyV⟩ := T.mem_degreeStage_iff.1 hyn
    let e : T.polynomialIndices n ↪ T.polynomial.Variable := Function.Embedding.sigmaMk n
    refine H ⟨n, i⟩ (c.embDomain e).support (c.embDomain e) y ?_ hy
      ⟨V, fun k hk ↦ Nat.lt_succ_iff.2 (hV k hk), hyV⟩ ?_
    · intro k hk
      rw [Finsupp.support_embDomain] at hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
      refine ⟨fun hij ↦ hc ?_, rfl⟩
      obtain rfl : j = i := eq_of_heq (Sigma.mk.inj hij).2
      exact hj
    · exact h.symm.trans ((add_comm _ _).trans (congrArg (· + _) (Finsupp.sum_embDomain (f := e)
        (g := fun k p ↦ T.coefficient p * T.differential (T.polynomial.generator k))).symm))

end General

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R}
  {T : Resolution R (ResidueField R) PEmpty.{u + 1} φ}

variable (T) in
/-- A Tate resolution of the residue field of a local ring is an acyclic closure if and only if its
complex of Γ-indecomposables is minimal: the coefficients of the variables in the boundaries of the
variables map to zero in the residue field. -/
theorem isAcyclicClosure_iff_variableCoeffs_eq_zero :
    T.IsAcyclicClosure ↔ ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0 := by
  have key := T.polynomial.forall_d_generator_ne_iff_variableCoeffs_mem T.differential
    T.exact_positive T.boundaryIdeal_eq_maximalIdeal
  rw [← ker_eq_maximalIdeal φ] at key
  simp only [RingHom.mem_ker] at key
  exact T.isAcyclicClosure_iff_forall_ne_sum_add.trans key

namespace IsAcyclicClosure

/-- **[Avr98, Theorem 6.3.5].** An acyclic closure $R\langle X\rangle$ of the residue field of a
local ring is a minimal resolution: its boundaries lie in $\mathfrak mR\langle X\rangle$.

Source statement: "If $(R,\mathfrak m,k)$ is a local ring and $R\langle X\rangle$ is an acyclic
closure of the $R$-algebra $k$, then $R\langle X\rangle$ is a minimal resolution of the $R$-module
$k$."

That $R\langle X\rangle$ is a resolution of `k` is part of the structure `Resolution`. -/
@[paper Avr98 "6.3.5"]
theorem differential_mem_maximalIdeal_smul_top (hT : T.IsAcyclicClosure) (a : T.A) :
    T.differential a ∈ maximalIdeal R • (⊤ : Submodule R T.A) :=
  T.differential_mem_maximalIdeal_smul_top (T.isAcyclicClosure_iff_variableCoeffs_eq_zero.1 hT) a

/-- **[Gul80, Theorem 2.3], (iii) implies (i), the variables of even degree.** If the Betti numbers
$b_n$ of the residue field of a local ring satisfy $b_n\le c(n+1)^{d-1}$ for all `n`, an acyclic
closure of the residue field with finitely many variables in each degree has at most `d` variables
of even degree.

Source statement (in the proof): "Let $f$ be a polynomial of degree $d-1$ such that $b_p(k)\le f(p)$
for all $p$.  We shall first show that in the product formula […] there are at most $d$ factors in
the denominator."

The factors in the denominator correspond to the variables of even degree: their numbers are the
exponents in the product formula for the Poincaré series (`deviation_eq`, [Avr98, Theorem 7.1.3]);
here `d = D + 1`, and a polynomial of degree $d-1$ is at most $c(n+1)^{d-1}$ for some `c`.
-/
@[paper Gul80 "2.3" "(iii) implies (i), the variables of even degree"]
theorem finite_even_and_card_le (hT : T.IsAcyclicClosure)
    [∀ i, Finite (T.polynomialIndices i)] {c D : ℕ}
    (h : ∀ n, bettiNumber R (ResidueField R) n ≤ c * (n + 1) ^ D) :
    Finite {i : Σ n, T.polynomialIndices n // Even (i.1 + 1)} ∧
      Nat.card {i : Σ n, T.polynomialIndices n // Even (i.1 + 1)} ≤ D + 1 :=
  have : ∀ i, Finite (T.polynomial.indices i) := ‹_›
  T.finite_even_and_card_le (T.isAcyclicClosure_iff_variableCoeffs_eq_zero.1 hT) h

/-- **[Gul80, Theorem 2.3], (iii) implies (i), all variables.** If the Betti numbers of the residue
field of a Noetherian local ring have polynomial growth, an acyclic closure of the residue field
with finitely many variables in each degree has finitely many variables.

Source statement (in the proof): "Hence from 1.5 we obtain $e_{2q+1}=0$ for all $q$
sufficiently large."

Here $e_i$ is the number of variables of degree `i`. -/
@[paper Gul80 "2.3" "(iii) implies (i), all variables"]
theorem finite_of_hasPolynomialGrowth [IsNoetherianRing R] (hT : T.IsAcyclicClosure)
    [∀ i, Finite (T.polynomialIndices i)]
    (h : HasPolynomialGrowth (bettiNumber R (ResidueField R))) :
    Finite (Σ n, T.polynomialIndices n) :=
  have : ∀ i, Finite (T.polynomial.indices i) := ‹_›
  T.finite_variable_of_hasPolynomialGrowth (T.isAcyclicClosure_iff_variableCoeffs_eq_zero.1 hT) h

end IsAcyclicClosure

end DividedPowers.TateResolution.Resolution
