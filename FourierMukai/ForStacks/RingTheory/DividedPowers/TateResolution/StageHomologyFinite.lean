/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StageHomologyBounded

/-!
# Bounded homology of the stages of a resolution with finitely many variables

Let $P\langle X\rangle$ be a resolution of the residue field of the Noetherian local ring `P`, with
finitely many variables, which is minimal: $\partial P\langle X\rangle\subseteq
\mathfrak mP\langle X\rangle$.  Then every differential graded
subalgebra $P\langle V\rangle$ on a set `V` of variables containing those of degree one has bounded
homology.

## Main results

* `…GradedDividedPowerPolynomial.exists_forall_exact_stage_of_finite`: the statement above.

## References

* [Gul71] T. H. Gulliksen, *A homological characterization of local complete intersections*.

## Tags

Tate resolution, homology, divided powers
-/

public section

universe u v w
open IsLocalRing

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [IsLocalRing P]
  [Algebra R P] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
  [IsCompatibleWithDifferential γ d]

omit [IsLocalRing P] [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d] in
private theorem exists_d_eq_of_mem_stageGrade_univ [Fintype G.Variable]
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ G.stageGrade Finset.univ m) (hda : d a = 0) :
    ∃ b ∈ G.stageGrade Finset.univ (m + 1), d b = a := by
  obtain ⟨b, hb, hdb⟩ := hexact m a hm ha.1 hda
  exact ⟨b, ⟨hb, G.mem_stage_of_mem hb fun i _ ↦ Finset.mem_univ i⟩, hdb⟩

/-- Let $P\langle X\rangle$ be a resolution of the residue field of the Noetherian local ring `P`
which is minimal and has finitely many variables, and let `V` be a set of
variables which contains those of degree one and the boundaries of whose elements lie in
$P\langle V\rangle$.  Then $H_m(P\langle V\rangle)=0$ for all large `m`.

This is the step of the proof of the theorem of [Gul71]: "Since `X` is acyclic we have
$q(X)=0<\infty$.  Hence, using lemma 2, `r` times we obtain $q(F)<\infty$."  The variables outside
`V` are adjoined in the order of their degrees; [Gul71, Lemma 2] is
`exists_forall_exact_stage_of_insert`. -/
theorem exists_forall_exact_stage_of_finite [IsNoetherianRing P] [Finite G.Variable]
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hmin : ∀ x, d x ∈ idealSubmodule ι (maximalIdeal P))
    (V : Finset G.Variable) (hV1 : ∀ i, G.varDegree i = 1 → i ∈ V)
    (hVd : ∀ i ∈ V, d (G.generator i) ∈ G.stage V) :
    ∃ N, ∀ m > N, ∀ a ∈ G.stageGrade V m, d a = 0 → ∃ b ∈ G.stageGrade V (m + 1), d b = a := by
  classical
  have := Fintype.ofFinite G.Variable
  suffices ∀ (n : ℕ) (W : Finset G.Variable), V ⊆ W → Wᶜ.card = n →
      (∀ i ∈ W, i ∉ V → ∀ a, G.varDegree a < G.varDegree i → a ∈ W) →
      ∃ N, ∀ m > N, ∀ a ∈ G.stageGrade W m, d a = 0 → ∃ b ∈ G.stageGrade W (m + 1), d b = a from
    this _ V subset_rfl rfl fun i hi hi' ↦ absurd hi hi'
  intro n
  induction n with
  | zero =>
    intro W _ hW _
    obtain rfl : W = Finset.univ := by simpa using hW
    exact ⟨0, fun m hm a ha hda ↦ G.exists_d_eq_of_mem_stageGrade_univ d hexact hm ha hda⟩
  | succ n ih =>
    intro W hVW hW hclosed
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image Wᶜ G.varDegree
      (Finset.card_pos.1 (hW ▸ n.succ_pos))
    have hjW : j ∉ W := Finset.mem_compl.1 hj
    have hlt (a) (ha : G.varDegree a < G.varDegree j) : a ∈ W := by
      by_contra h
      exact ha.not_ge (hjmin a (Finset.mem_compl.2 h))
    refine G.exists_forall_exact_stage_of_insert d hexact hJ hmin W (fun i hi ↦ hVW (hV1 i hi))
      (fun i hi ↦ ?_) hjW (G.d_generator_mem_stage_of_forall_lt hlt)
      (ih (insert j W) (hVW.trans (Finset.subset_insert _ _)) ?_ fun i hi hiV a ha ↦ ?_)
    · by_cases hiV : i ∈ V
      · exact G.stage_mono hVW (hVd i hiV)
      · exact G.d_generator_mem_stage_of_forall_lt (hclosed i hi hiV)
    · rw [Finset.compl_insert, Finset.card_erase_of_mem hj, hW, Nat.add_sub_cancel]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Finset.mem_insert_of_mem (hlt a ha)
      · exact Finset.mem_insert_of_mem (hclosed i hi hiV a ha)

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
