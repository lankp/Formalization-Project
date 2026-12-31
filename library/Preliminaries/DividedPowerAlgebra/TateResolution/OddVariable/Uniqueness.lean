/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/OddVariable/Uniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension

/-!
# Uniqueness of the divided powers of the algebra with an odd variable

Let $A$ be strictly graded-commutative with divided powers $\gamma$ on its positive even part, and
$T$ of odd degree $d$. Divided powers of $A\langle T \rangle$ that extend $\gamma$ satisfy
$\gamma_n(x + yT) = \gamma_n(x) + \gamma_{n-1}(x) y T$ for $x$ positive even and $y$ odd. Hence
there is at most one such structure.

## Main definitions

* `DividedPowers.TateResolution.IsOddVariableDividedPowerExtension`: divided powers of
  $A\langle T \rangle$ extend those of $A$.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

section OddDividedPowers

open OddVariableExtension
open scoped RightActions

attribute [local implicit_reducible] TwistedModule

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- A divided power structure on an odd-variable extension is compatible with the one on its
coefficient algebra if the canonical inclusion preserves all divided powers. -/
def IsOddVariableDividedPowerExtension (Aᵢ : ℕ → Submodule R A)
    [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ] (d : ℕ)
    (gamma : DividedPowerStructure Aᵢ)
    (delta : DividedPowerStructure (OddVariableExtension.grade Aᵢ d)) : Prop :=
  ∀ (n : ℕ) (x : A), x ∈ positiveEvenPart Aᵢ →
    delta.dpow n (inclusion Aᵢ d x) = inclusion Aᵢ d (gamma.dpow n x)

variable {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] {d : ℕ}

private theorem mem_iSup_grade_iff {p c : ℕ → ℕ} (hc : ∀ e, p (c e) = 2 * e + 1 + d)
    (hp : ∀ e, d ≤ p e → ∃ e', p e - d = 2 * e' + 1) {z : OddVariableExtension Aᵢ d} :
    z ∈ ⨆ e, OddVariableExtension.grade Aᵢ d (p e) ↔
      (coefficients Aᵢ d z).1 ∈ ⨆ e, Aᵢ (p e) ∧ (coefficients Aᵢ d z).2 ∈ oddPart Aᵢ := by
  constructor
  · have hle : ⨆ e, OddVariableExtension.grade Aᵢ d (p e) ≤
        ((⨆ e, Aᵢ (p e)).prod (oddPart Aᵢ)).comap (coefficients Aᵢ d).toLinearMap := by
      refine iSup_le fun e z hz ↦ ⟨Submodule.mem_iSup_of_mem e hz.1, ?_⟩
      have hz2 := ((mem_grade_coefficients_iff Aᵢ d (p e) z).mp hz).2
      split_ifs at hz2 with hle
      · obtain ⟨e', he'⟩ := hp e hle
        exact Submodule.mem_iSup_of_mem e' (he' ▸ hz2)
      · exact (Submodule.mem_bot R).mp hz2 ▸ Submodule.zero_mem _
    exact fun hz ↦ hle hz
  · rintro ⟨h₁, h₂⟩
    have h₁' : (⨆ e, Aᵢ (p e)) ≤ (⨆ e, OddVariableExtension.grade Aᵢ d (p e)).comap
        (inclusionAlgHom Aᵢ d).toLinearMap :=
      iSup_le fun e x hx ↦ Submodule.mem_iSup_of_mem e (inclusion_mem_grade Aᵢ d (p e) hx)
    have h₂' : oddPart Aᵢ ≤ (⨆ e, OddVariableExtension.grade Aᵢ d (p e)).comap
        ((coefficients Aᵢ d).symm.toLinearMap ∘ₗ LinearMap.inr R A A) :=
      iSup_le fun e y hy ↦ Submodule.mem_iSup_of_mem (c e) (hc e ▸ inr_mem_grade Aᵢ d hy)
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z]
    exact Submodule.add_mem _ (h₁' h₁) (h₂' h₂)

/-- For $d$ odd an element $a + bT$ lies in the positive even part of $A\langle T \rangle$ if and
only if $a$ lies in the positive even part and $b$ in the odd part of $A$. -/
theorem mem_positiveEvenPart_grade_iff (hd_odd : Odd d) {z : OddVariableExtension Aᵢ d} :
    z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d) ↔
      (coefficients Aᵢ d z).1 ∈ positiveEvenPart Aᵢ ∧ (coefficients Aᵢ d z).2 ∈ oddPart Aᵢ := by
  obtain ⟨q, hq⟩ := hd_odd
  exact mem_iSup_grade_iff (p := fun e ↦ 2 * (e + 1)) (c := (· + q)) (fun e ↦ by lia)
    fun e he ↦ ⟨e - q, by lia⟩

private theorem mem_evenPart_grade_iff (hd_odd : Odd d) {z : OddVariableExtension Aᵢ d} :
    z ∈ evenPart (OddVariableExtension.grade Aᵢ d) ↔
      (coefficients Aᵢ d z).1 ∈ evenPart Aᵢ ∧ (coefficients Aᵢ d z).2 ∈ oddPart Aᵢ := by
  obtain ⟨q, hq⟩ := hd_odd
  exact mem_iSup_grade_iff (p := fun e ↦ 2 * e) (c := (· + q + 1)) (fun e ↦ by lia)
    fun e he ↦ ⟨e - q - 1, by lia⟩

private theorem dpow_add_of_dpow_eq_zero
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
    (delta : DividedPowerStructure 𝒜) {n : ℕ} {u v : A}
    (hu : u ∈ positiveEvenPart 𝒜) (hv : v ∈ positiveEvenPart 𝒜)
    (hvan : ∀ m, 1 < m → delta.dpow m v = 0) :
    delta.dpow (n + 1) (u + v) = delta.dpow (n + 1) u + delta.dpow n u * v := by
  rw [delta.dpow_add hu hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [delta.dpow_zero hv, delta.dpow_one hv, add_comm]
  · intro k hk
    rw [hvan _ (by have := Finset.mem_range.mp hk; lia), mul_zero]

private theorem inclusion_mul_generator (a : A) :
    inclusion Aᵢ d a * generator Aᵢ d =
      TrivSqZeroExt.inr (show TwistedModule Aᵢ d from a) := by
  simp [inclusion, generator, TrivSqZeroExt.inl_mul_inr]

private theorem inclusion_mem_positiveEvenPart (hd_odd : Odd d) {x : A}
    (hx : x ∈ positiveEvenPart Aᵢ) :
    inclusion Aᵢ d x ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d) :=
  (mem_positiveEvenPart_grade_iff hd_odd).mpr ⟨hx, Submodule.zero_mem _⟩

private theorem inclusion_mul_generator_mem_positiveEvenPart (hd_odd : Odd d) {y : A}
    (hy : y ∈ oddPart Aᵢ) : inclusion Aᵢ d y * generator Aᵢ d ∈
      positiveEvenPart (OddVariableExtension.grade Aᵢ d) := by
  rw [inclusion_mul_generator]
  exact (mem_positiveEvenPart_grade_iff hd_odd).mpr ⟨Submodule.zero_mem _, hy⟩

variable [IsStrictlyGradedComm Aᵢ]

private theorem dpow_inclusion_mul_generator_eq_zero (hd_odd : Odd d)
    (delta : DividedPowerStructure (OddVariableExtension.grade Aᵢ d)) {y : A}
    (hy : y ∈ oddPart Aᵢ) (n : ℕ) (hn : 1 < n) :
    delta.dpow n (inclusion Aᵢ d y * generator Aᵢ d) = 0 := by
  induction hy using Submodule.iSup_induction' generalizing n with
  | mem e y hy =>
    obtain ⟨q, hq⟩ := hd_odd
    exact delta.dpow_mul_odd (e := q) hn (inclusion_mem_grade Aᵢ d (2 * e + 1) hy)
      (by simpa [hq] using generator_mem_grade Aᵢ d)
  | zero => rw [map_zero, zero_mul, dpow_zero_eq_zero delta (by lia)]
  | add y z hy hz ihy ihz =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have hy' := inclusion_mul_generator_mem_positiveEvenPart (Aᵢ := Aᵢ) hd_odd hy
    rw [map_add, add_mul, dpow_add_of_dpow_eq_zero delta hy'
      (inclusion_mul_generator_mem_positiveEvenPart hd_odd hz) ihz, ihy _ hn, zero_add]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [delta.dpow_one hy', inclusion_mul_generator, inclusion_mul_generator,
        TrivSqZeroExt.inr_mul_inr]
    · rw [ihy _ (by lia), zero_mul]

private theorem dpow_inclusion_add_oddFormula
    {gamma : DividedPowerStructure Aᵢ} (hd_odd : Odd d)
    {delta : DividedPowerStructure (OddVariableExtension.grade Aᵢ d)}
    (hExt : IsOddVariableDividedPowerExtension Aᵢ d gamma delta)
    (n : ℕ) {x y : A} (hx : x ∈ positiveEvenPart Aᵢ) (hy : y ∈ oddPart Aᵢ) :
    delta.dpow (n + 1) (inclusion Aᵢ d x + inclusion Aᵢ d y * generator Aᵢ d) =
      inclusion Aᵢ d (gamma.dpow (n + 1) x) +
        inclusion Aᵢ d (gamma.dpow n x * y) * generator Aᵢ d := by
  rw [dpow_add_of_dpow_eq_zero delta (inclusion_mem_positiveEvenPart hd_odd hx)
    (inclusion_mul_generator_mem_positiveEvenPart hd_odd hy)
    (dpow_inclusion_mul_generator_eq_zero hd_odd delta hy), hExt _ x hx, hExt _ x hx, map_mul,
    mul_assoc]

private theorem oddVariableDividedPowerStructure_unique
    {gamma : DividedPowerStructure Aᵢ} (hd_odd : Odd d)
    {delta epsilon : DividedPowerStructure (OddVariableExtension.grade Aᵢ d)}
    (hdelta : IsOddVariableDividedPowerExtension Aᵢ d gamma delta)
    (hepsilon : IsOddVariableDividedPowerExtension Aᵢ d gamma epsilon) :
    delta = epsilon := by
  apply DividedPowerStructure.ext
  funext n z
  by_cases hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)
  · obtain ⟨hx, hy⟩ := (mem_positiveEvenPart_grade_iff hd_odd).mp hz
    cases n with
    | zero => rw [delta.dpow_zero hz, epsilon.dpow_zero hz]
    | succ n =>
      rw [← inclusion_fst_add_inclusion_snd_mul_generator Aᵢ d z]
      exact (dpow_inclusion_add_oddFormula hd_odd hdelta n hx hy).trans
        (dpow_inclusion_add_oddFormula hd_odd hepsilon n hx hy).symm
  · rw [delta.dpow_null hz, epsilon.dpow_null hz]

end OddDividedPowers

end DividedPowers.TateResolution
