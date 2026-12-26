/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureExistence
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureMinimal
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.MinimalAlgebraResolution
public import FourierMukai.Tags.Attribute

/-!
# Minimal algebra resolutions from Tate's construction

Let `R` be a local ring with residue field `k` and let $R\langle X\rangle$ be an acyclic closure of
`k` with finitely many variables in each degree.  The variables, ordered by their degrees and in an
arbitrary way within each degree, satisfy the conditions of [Gul68]: the boundaries of those of
degree one minimally generate `𝔪`, and the boundary of a variable of larger degree is not a boundary
of the subalgebra on the preceding variables.  Hence $R\langle X\rangle$ is a minimal resolution of
`k`.

## Main results

* `…GradedDividedPowerPolynomial.exists_linearOrder_locallyFiniteOrderBot`: an ordering of the
  variables by an initial segment of the natural numbers, for which the degree is monotone.
* `…Resolution.IsAcyclicClosure.differential_mem_idealSubmodule`: an acyclic closure of `k` with
  finitely many variables in each degree is minimal.
* `…Resolution.exists_isMinimal_residueField`: the existence of minimal algebra resolutions.

## References

* [Gul68] T. H. Gulliksen, *A proof of the existence of minimal R-algebra resolutions*.

## Tags

minimal resolution, acyclic closure, Tate resolution, divided powers
-/

public section

universe u v w

open IsLocalRing

namespace DividedPowers.TateResolution

/-- The variables of a graded divided power polynomial algebra with finitely many variables in each
degree have a linear order in which every variable has finitely many predecessors and for which the
degree is monotone. -/
theorem GradedDividedPowerPolynomial.exists_linearOrder_locallyFiniteOrderBot {R : Type u}
    {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
    {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    [∀ n, Finite (G.indices n)] :
    ∃ (_ : LinearOrder G.Variable) (_ : LocallyFiniteOrderBot G.Variable),
      Monotone G.varDegree := by
  classical
  obtain ⟨_, hord⟩ := G.exists_linearOrder_monotone_varDegree
  have hfin (a : G.Variable) : (Set.Iic a).Finite :=
    ((Finset.range (G.varDegree a)).finite_toSet.biUnion fun n _ ↦
      Set.finite_range (Sigma.mk (β := G.indices) n)).subset fun i hi ↦
        Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (hord hi))) ⟨i.2, rfl⟩
  exact ⟨_, .ofIic _ (fun a ↦ (hfin a).toFinset) fun a b ↦ (hfin a).mem_toFinset, hord⟩

namespace Resolution

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict
  Resolution.dga Resolution.compatible

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R}
  {T : Resolution R (ResidueField R) PEmpty.{u + 1} φ}

namespace IsAcyclicClosure

private theorem exists_finsuppSum_of_mem_span {i : T.polynomial.Variable}
    {p : MvPolynomial PEmpty.{u + 1} R}
    (hp : p ∈ Ideal.span {q | ∃ k ≠ i, T.polynomial.varDegree k = 1 ∧
      T.coefficient q = T.differential (T.polynomial.generator k)}) :
    ∃ c : T.polynomial.Variable →₀ MvPolynomial PEmpty.{u + 1} R,
      (∀ k ∈ c.support, k ≠ i ∧ T.polynomial.varDegree k = 1) ∧ T.coefficient p =
        c.sum fun k q ↦ T.coefficient q * T.differential (T.polynomial.generator k) := by
  classical
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, hne, hk, hq⟩ := hq
    refine ⟨Finsupp.single k 1, fun l hl ↦ ?_, by simp [hq]⟩
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hl)]
    exact ⟨hne, hk⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add q q' _ _ hq hq' =>
    obtain ⟨c, hc, h⟩ := hq
    obtain ⟨c', hc', h'⟩ := hq'
    refine ⟨c + c', fun k hk ↦ (Finset.mem_union.1 (Finsupp.support_add hk)).elim (hc k)
      (hc' k), ?_⟩
    rw [map_add, h, h', Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
  | smul r q _ hq =>
    obtain ⟨c, hc, h⟩ := hq
    refine ⟨r • c, fun k hk ↦ hc k (Finsupp.support_smul hk), ?_⟩
    rw [smul_eq_mul, map_mul, h, Finsupp.sum_smul_index' (by simp), Finsupp.sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_eq_mul, map_mul, mul_assoc]

/-- In an acyclic closure, the boundary of a variable is not a boundary of an element of the algebra
on the preceding variables. -/
private theorem differential_ne_of_mem_stage_Iio (hT : T.IsAcyclicClosure)
    [LinearOrder T.polynomial.Variable] [LocallyFiniteOrderBot T.polynomial.Variable]
    {i : T.polynomial.Variable} {y : T.A}
    (hy : y ∈ T.polynomial.stage (Finset.Iio i)) :
    T.differential y ≠ T.differential (T.polynomial.generator i) := by
  intro h
  have H := T.isAcyclicClosure_iff_forall_ne_sum_add.1 hT
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (T.polynomial.varDegree_pos i).ne'
  have hdi : T.differential (T.polynomial.generator i) ∈ T.grade m :=
    IsDifferentialGradedAlgebra.d_mem (𝒜 := T.grade) (by
      have hg := T.polynomial.generator_mem_grade i
      rwa [hm] at hg)
  have hy' := T.polynomial.gradedPart_mem_stage hy (m + 1)
  have hyd := gradedPart_mem T.grade y (m + 1)
  have hdy : T.differential (gradedPart T.grade y (m + 1)) =
      T.differential (T.polynomial.generator i) := by
    rw [← gradedPart_differential, h, gradedPart_of_mem_same T.grade hdi]
  obtain ⟨w, hw, hV, hyw⟩ := T.polynomial.exists_eq_sum_variableCoeffs_add hyd
  refine H i (T.polynomial.variableCoeffs (gradedPart T.grade y (m + 1))).support
    (T.polynomial.variableCoeffs (gradedPart T.grade y (m + 1))) w (fun k hk ↦ ⟨?_, ?_⟩)
    (hm ▸ hw) (hm ▸ hV) ?_
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk
      (T.polynomial.variableCoeffs_eq_zero_of_mem_stage hyd hy' (by simp))
  · exact (T.polynomial.varDegree_eq_of_variableCoeffs_ne_zero hyd
      (Finsupp.mem_support_iff.1 hk)).trans hm.symm
  · rw [← hdy]
    conv_lhs => rw [hyw]
    rw [map_add, Finsupp.sum, map_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦
      T.polynomial.d_coefficient_mul T.differential _ _)

/-- **Acyclic closures are minimal.** An acyclic closure of the residue field with finitely many
variables in each degree is a minimal resolution: its boundaries lie in
$\mathfrak mR\langle X\rangle$. -/
theorem differential_mem_idealSubmodule (hT : T.IsAcyclicClosure)
    [∀ n, Finite (T.polynomialIndices n)] (x : T.A) :
    T.differential x ∈ idealSubmodule T.coefficient
      (maximalIdeal (MvPolynomial PEmpty.{u + 1} R)) := by
  have : ∀ n, Finite (T.polynomial.indices n) := ‹_›
  obtain ⟨_, _, hord⟩ := T.polynomial.exists_linearOrder_locallyFiniteOrderBot
  have H := T.isAcyclicClosure_iff_forall_ne_sum_add.1 hT
  refine GradedDividedPowerPolynomial.d_mem_idealSubmodule_maximalIdeal hord T.exact_positive
    T.boundaryIdeal_eq_maximalIdeal (fun i hi p hp h ↦ ?_) (fun i hi y hy h ↦ ?_) x
  · -- the boundaries of degree zero minimally generate the maximal ideal
    obtain ⟨c, hc⟩ : ∃ c : T.polynomial.Variable →₀ MvPolynomial PEmpty.{u + 1} R,
        (∀ k ∈ c.support, k ≠ i ∧ T.polynomial.varDegree k = 1) ∧ T.coefficient p =
          c.sum fun k q ↦ T.coefficient q * T.differential (T.polynomial.generator k) :=
      exists_finsuppSum_of_mem_span hp
    exact H i c.support c 0 (fun k hk ↦ hi ▸ hc.1 k hk) (zero_mem _)
      ⟨∅, by simp, zero_mem _⟩ (by rw [h, hc.2, map_zero, add_zero]; rfl)
  · exact hT.differential_ne_of_mem_stage_Iio hy h

end IsAcyclicClosure

/-- **Theorem** ([Gul68]), existence. The residue field of a Noetherian local ring `R` has a minimal
resolution which is a divided power polynomial algebra over `R`.

Source statement: "Let $R$ be a local Noetherian ring with maximal ideal $\mathfrak m$. There exists
an $R$-algebra $X$ which is an $R$-free resolution of $R/\mathfrak m$ with the property (i)
$dX\subset\mathfrak mX$ $d$ being the differential on $X$."

The algebra is Tate's: "In [4] Tate showed that there exists an $R$-algebra $X$ satisfying
(ii)–(v)". The part of the theorem on every algebra with these properties is
`GradedDividedPowerPolynomial.d_mem_idealSubmodule_maximalIdeal`. -/
@[paper Gul68 "Theorem" "existence"]
theorem exists_isMinimal_residueField (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    ∃ (φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R)
      (T : Resolution R (ResidueField R) PEmpty.{u + 1} φ),
      (∀ n, Finite (T.polynomialIndices n)) ∧ ∀ x, T.differential x ∈ idealSubmodule T.coefficient
        (maximalIdeal (MvPolynomial PEmpty.{u + 1} R)) := by
  obtain ⟨φ, T, hT, hfin⟩ := exists_isAcyclicClosure_residueField R
  exact ⟨φ, T, hfin, hT.differential_mem_idealSubmodule⟩

end Resolution

end DividedPowers.TateResolution
