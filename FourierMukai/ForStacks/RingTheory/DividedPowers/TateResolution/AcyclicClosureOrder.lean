/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureExistence
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureMinimal
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.MinimalAlgebraResolution
import FourierMukai.Tags.Attribute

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

universe u v w

open IsLocalRing

namespace DividedPowers.TateResolution

section Homogeneous

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜]

/-- The homogeneous components of a boundary are the boundaries of the homogeneous components. -/
theorem gradedPart_d (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] (x : A) (m : ℕ) :
    gradedPart 𝒜 (d x) m = d (gradedPart 𝒜 x (m + 1)) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, gradedPart_zero, gradedPart_zero, map_zero]
  | add x y hx hy => rw [map_add, gradedPart_add, hx, hy, gradedPart_add, map_add]
  | @homogeneous i x =>
    cases i with
    | zero =>
      rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) x.2, gradedPart_zero,
        gradedPart_of_mem_ne 𝒜 x.2 (by lia), map_zero]
    | succ i =>
      have hd : d x ∈ 𝒜 i := IsDifferentialGradedAlgebra.d_mem x.2
      rcases eq_or_ne i m with rfl | hne
      · rw [gradedPart_of_mem_same 𝒜 hd, gradedPart_of_mem_same 𝒜 x.2]
      · rw [gradedPart_of_mem_ne 𝒜 hd hne, gradedPart_of_mem_ne 𝒜 x.2 (by lia), map_zero]

/-- The homogeneous components of an element of the stage on `V` lie in the stage. -/
theorem GradedDividedPowerPolynomial.gradedPart_mem_stage {P : Type v} [CommRing P] [Algebra R P]
    [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
    (G : GradedDividedPowerPolynomial 𝒜 γ ι) (V : Finset G.Variable) {x : A} (hx : x ∈ G.stage V)
    (m : ℕ) : gradedPart 𝒜 x m ∈ G.stage V := by
  let K : Subring A :=
    { carrier := {x | ∀ m, gradedPart 𝒜 x m ∈ G.stage V}
      mul_mem' := fun {a b} ha hb m ↦ by
        obtain ⟨s, hs⟩ := exists_gradedPart_decomposition 𝒜 a
        obtain ⟨t, ht⟩ := exists_gradedPart_decomposition 𝒜 b
        have hkey := gradedPart_mul_sum 𝒜 (s := s) (t := t) (gradedPart 𝒜 a) (gradedPart 𝒜 b) m
        rw [← hs, ← ht] at hkey
        rw [hkey]
        refine sum_mem fun i _ ↦ sum_mem fun k _ ↦ ?_
        exact gradedPart_mem_subring_of_mem_grade 𝒜 (SetLike.mul_mem_graded (gradedPart_mem 𝒜 a i)
          (gradedPart_mem 𝒜 b k)) _ (mul_mem (ha i) (hb k)) m
      one_mem' := gradedPart_mem_subring_of_mem_grade 𝒜 (SetLike.one_mem_graded 𝒜) _ (one_mem _)
      add_mem' := fun ha hb m ↦ by rw [gradedPart_add]; exact add_mem (ha m) (hb m)
      zero_mem' := fun m ↦ by rw [gradedPart_zero]; exact zero_mem _
      neg_mem' := fun ha m ↦ by rw [gradedPart_neg]; exact neg_mem (ha m) }
  exact stage_le (K := K)
    (fun p ↦ gradedPart_mem_subring_of_mem_grade 𝒜 (G.coefficient_mem p) _ (G.coeff_mem_stage V p))
    (fun i hi k hk ↦ gradedPart_mem_subring_of_mem_grade 𝒜 (G.variablePower_mem_grade i k hk) _
      (G.variablePower_mem_stage hi k)) hx m

end Homogeneous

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

/-- **Acyclic closures satisfy the conditions of [Gul68].** An acyclic closure of the residue field
with finitely many variables in each degree is a minimal resolution: its boundaries lie in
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
          c.sum fun k q ↦ T.coefficient q * T.differential (T.polynomial.generator k) := by
      classical
      clear h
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
    exact H i c.support c 0 (fun k hk ↦ hi ▸ hc.1 k hk) (zero_mem _)
      ⟨∅, by simp, zero_mem _⟩ (by rw [h, hc.2, map_zero, add_zero]; rfl)
  · -- a boundary `dy` with `y` in the preceding variables
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (T.polynomial.varDegree_pos i).ne'
    have hdi : T.differential (T.polynomial.generator i) ∈ T.grade m :=
      IsDifferentialGradedAlgebra.d_mem (𝒜 := T.grade) (by
        have hg := T.polynomial.generator_mem_grade i
        rwa [hm] at hg)
    have hy' := T.polynomial.gradedPart_mem_stage T.grade _ hy (m + 1)
    have hyd := gradedPart_mem T.grade y (m + 1)
    have hdy : T.differential (gradedPart T.grade y (m + 1)) =
        T.differential (T.polynomial.generator i) := by
      rw [← gradedPart_d, h, gradedPart_of_mem_same T.grade hdi]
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
