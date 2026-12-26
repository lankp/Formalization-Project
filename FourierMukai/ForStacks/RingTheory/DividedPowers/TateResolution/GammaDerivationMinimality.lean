/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationIterate
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.IdealSubmodule
public import FourierMukai.Tags.Attribute
public import Mathlib.Order.Sigma

/-!
# Minimality of a divided power polynomial algebra with minimal Γ-indecomposables

Let `P` be a local ring with maximal ideal `𝔪` and residue field `k`, and let `A = P⟨X⟩` be a graded
divided power polynomial algebra over `P` with a differential compatible with the divided powers.
Assume that `A` is a resolution of `k` (acyclic in positive degrees, with `H₀(A) = P/𝔪`) and that
the complex of Γ-indecomposables is minimal: the coefficients $c_x(\partial x')$ of the variables in
the differentials of the variables lie in `𝔪`.  Then there are chain Γ-derivations dual to the
variables, and $\partial(A)\subseteq\mathfrak mA$.

## Main results

* `…GradedDividedPowerPolynomial.exists_forall_isGammaDerivation_dual_generator`: the chain
  Γ-derivations $\vartheta_i$ with $\vartheta_i(x_i)=1$ and $\vartheta_i(x_h)=0$ for the other
  variables with $|x_h|\le|x_i|$.
* `…GradedDividedPowerPolynomial.d_mem_idealSubmodule_of_variableCoeffs_mem`:
  $\partial(A)\subseteq\mathfrak mA$.

## Implementation notes

"`A` is a resolution of `k`" is the pair of hypotheses `hexact` (every cycle of positive degree is a
boundary) and `hJ` (the ideal `boundaryIdeal` of the coefficients which are boundaries is `𝔪`).
Minimality of the Γ-indecomposables is `hmin`, in the coordinates `variableCoeffs`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Section 6.3.

## Tags

divided powers, derivation, minimal resolution, acyclic closure
-/

public section

universe u v w

open IsLocalRing

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

/-- The variables of a graded divided power polynomial algebra have a linear order for which the
degree is monotone ([Avr98, Remark 6.2.1]: "Order $X$ […] first by $x_\lambda<x_\mu$ if
$|x_\lambda|<|x_\mu|$, then by well-ordering each $X_n$"). -/
theorem exists_linearOrder_monotone_varDegree {R : Type u} {P : Type v} {A : Type w} [CommRing R]
    [Ring P] [Algebra R P] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
    (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    ∃ _ : LinearOrder G.Variable, Monotone G.varDegree := by
  classical
  let (n : ℕ) : LinearOrder (G.indices n) := linearOrderOfSTO WellOrderingRel
  let o : LinearOrder (_root_.Lex (Σ n, G.indices n)) := inferInstance
  refine ⟨o, fun i j hij ↦ ?_⟩
  have hle : (toLex i : _root_.Lex (Σ n, G.indices n)) ≤ toLex j := hij
  rcases Sigma.Lex.le_def.1 hle with h | ⟨h, -⟩
  · exact Nat.succ_le_succ (le_of_lt h)
  · exact Nat.succ_le_succ (le_of_eq h)

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [IsLocalRing P]
  [Algebra R P] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
  [IsCompatibleWithDifferential γ d]

/-- **Lemma 6.3.3 (1)** [Avr98]. Chain Γ-derivations dual to the variables: $\vartheta_i$ has degree
$-|x_i|$, is `1` at $x_i$ and vanishes at the other variables of degree at most $|x_i|$.

Source statement: "If $A\langle X\rangle$ is an acyclic closure of $k$ over $A$, then there exist
$A$–linear chain Γ-derivations $\vartheta_i\colon A\langle X\rangle\to A\langle X\rangle$ for
$i\ge1$, such that: (1) $\vartheta_i(x_h)=0$ for $|x_h|\le|x_i|$ and $h\ne i$, and
$\vartheta_i(x_h)=1$ for $h=i$. (2) Each $\vartheta_i$ is unique up to an $A$–linear Γ-derivation
homotopy. (3) When $I$ is an indexing sequence, $q$ is such that $i_j=0$ for $j>q$,
$\vartheta^I=\vartheta_q^{i_q}\cdots\vartheta_1^{i_1}$, and $H$ is an indexing sequence, then
$\vartheta^Ix^{(H)}=0$ for $H<I$ and $\vartheta^Ix^{(H)}=1$ for $H=I$."

The Lean statement assumes, in place of "acyclic closure", that `P⟨X⟩` is a resolution of `k`
(`hexact`, `hJ`) with minimal complex of Γ-indecomposables (`hmin`). The print's `A` is the local
ring `P`, in degree zero, and its $A\langle X\rangle$ is `A`. -/
@[paper Avr98 "6.3.3" "(1), coefficients in degree 0"]
theorem exists_forall_isGammaDerivation_dual_generator
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hmin : ∀ i j, G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P) :
    ∃ ϑ : G.Variable → Module.End R A, ∀ i,
      G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i) ∧
      d ∘ₗ ϑ i = DifferentialGraded.gradedSign R (G.varDegree i) • (ϑ i ∘ₗ d) ∧
      ϑ i (G.generator i) = 1 ∧
      ∀ h, h ≠ i → G.varDegree h ≤ G.varDegree i → ϑ i (G.generator h) = 0 := by
  choose ϑ h1 h2 h3 h4 using fun i ↦
    G.exists_isGammaDerivation_self_generator d hexact i fun j _ ↦ hJ ▸ hmin i j
  refine ⟨ϑ, fun i ↦ ⟨h1 i, h2 i, h3 i, fun h hne hle ↦ ?_⟩⟩
  rcases hle.eq_or_lt with heq | hlt
  · exact h4 i h hne heq
  · exact eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia)
      ((h1 i).map_mem (G.generator_mem_grade h))

omit [IsLocalRing P] in
/-- The composite $\vartheta^I$ on a sum in the standard basis, followed by the projection to the
coefficients. -/
private theorem coefficientProj_iterateDual_monomialSumMap [LinearOrder G.Variable]
    {ϑ : G.Variable → Module.End R A}
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (I : G.Variable →₀ ℕ) (c : (G.Variable →₀ ℕ) →₀ P) :
    G.coefficientProj (iterateDual ϑ I (G.monomialSumMap c)) =
      ∑ H ∈ c.support, G.coefficientProj (iterateDual ϑ I (G.monomial H)) * c H := by
  rw [monomialSumMap_apply, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [iterateDual_mul_coefficient hϑ, map_mul, coefficientProj_coefficient]

/-- The coefficients of a boundary in the standard basis lie in the maximal ideal, when `P⟨X⟩` is a
resolution of the residue field with minimal complex of Γ-indecomposables. -/
theorem coeff_mem_maximalIdeal_of_monomialSumMap_eq_d [LinearOrder G.Variable]
    (hord : Monotone G.varDegree)
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hmin : ∀ i j, G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P)
    {c : (G.Variable →₀ ℕ) →₀ P} (hc : ∀ ν ∈ c.support, G.IsAdmissible ν) {b : A}
    (hb : G.monomialSumMap c = d b) (ν : G.Variable →₀ ℕ) : c ν ∈ maximalIdeal P := by
  classical
  obtain ⟨ϑ, hϑ⟩ := G.exists_forall_isGammaDerivation_dual_generator d hexact hJ hmin
  have hΓ i := (hϑ i).1
  have h1 i := (hϑ i).2.2.1
  have h0 i := (hϑ i).2.2.2
  by_contra hν
  obtain ⟨I, hI, hmax⟩ := (c.support.filter fun ν ↦ c ν ∉ maximalIdeal P).exists_max_image
    toColex ⟨ν, Finset.mem_filter.2
      ⟨Finsupp.mem_support_iff.2 fun h ↦ hν (h ▸ Ideal.zero_mem _), hν⟩⟩
  obtain ⟨hIs, hIc⟩ := Finset.mem_filter.1 hI
  refine hIc ?_
  have hleft : G.coefficientProj (iterateDual ϑ I (d b)) ∈ maximalIdeal P := by
    obtain ⟨s, hs⟩ := exists_iterateDual_d_eq_smul d (fun i ↦ (hϑ i).2.1) I b
    rw [hs, map_smul, Algebra.smul_def, ← hJ]
    exact Ideal.mul_mem_left _ _ (G.coefficientProj_d_mem_boundaryIdeal d _)
  rw [← hb, coefficientProj_iterateDual_monomialSumMap G hΓ, ← Finset.add_sum_erase _ _ hIs,
    iterateDual_monomial_self hord hΓ h1 h0 (hc I hIs), map_one, one_mul] at hleft
  refine (Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun H hH ↦ ?_)).1 hleft
  obtain ⟨hne, hHs⟩ := Finset.mem_erase.1 hH
  by_cases hHc : c H ∈ maximalIdeal P
  · exact Ideal.mul_mem_left _ _ hHc
  · have hlt : toColex H < toColex I := lt_of_le_of_ne
      (hmax H (Finset.mem_filter.2 ⟨hHs, hHc⟩)) fun h ↦ hne (toColex_inj.1 h)
    rw [iterateDual_monomial_of_toColex_lt hord hΓ h1 h0 (hc H hHs) (hc I hIs) hlt, map_zero,
      zero_mul]
    exact Ideal.zero_mem _

/-- **Theorem 6.3.4** [Avr98], for coefficients in degree zero: $\partial(P\langle
X\rangle)\subseteq \mathfrak mP\langle X\rangle$.

Source statement: "Let $A$ be a DG algebra, such that $A_0$ is a local ring $(R,\mathfrak m,k)$, and
each $R$–module $H_n(A)$ is finitely generated. If $A\langle X\rangle$ is an acyclic closure of $k$
over $A$, then $\partial(A\langle X\rangle)\subseteq JA\langle X\rangle$, where $J_0=\mathfrak m$,
and $J_n=A_n$ for $n>0$."

This is the case $A=A_0$, where $J=\mathfrak m$.

The Lean statement assumes, in place of "acyclic closure", that `P⟨X⟩` is a resolution of `k`
(`hexact`, `hJ`) with minimal complex of Γ-indecomposables (`hmin`). The print's `A` is the local
ring `P`, in degree zero, and its $A\langle X\rangle$ is `A`. -/
@[paper Avr98 "6.3.4" "coefficients in degree 0"]
theorem d_mem_idealSubmodule_of_variableCoeffs_mem
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hmin : ∀ i j, G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P) (a : A) :
    d a ∈ idealSubmodule ι (maximalIdeal P) := by
  obtain ⟨_, hord⟩ := G.exists_linearOrder_monotone_varDegree
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a a' ha ha' => rw [map_add]; exact Submodule.add_mem _ ha ha'
  | @homogeneous n a =>
    obtain ⟨m, hm⟩ : ∃ m, d a ∈ 𝒜 m := by
      cases n with
      | zero => exact ⟨0, by rw [IsDifferentialGradedAlgebra.d_grade_zero a.2]; exact zero_mem _⟩
      | succ n => exact ⟨n, IsDifferentialGradedAlgebra.d_mem a.2⟩
    obtain ⟨c, hc, hca⟩ := exists_monomialSumMap_eq_of_mem (G := G) hm
    rw [← hca, monomialSumMap_apply]
    refine Submodule.sum_mem _ fun ν _ ↦ G.mul_coefficient_mem_idealSubmodule ?_ _
    exact G.coeff_mem_maximalIdeal_of_monomialSumMap_eq_d d hord hexact hJ hmin
      (fun ν hν ↦ (hc ν hν).1) hca ν

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
