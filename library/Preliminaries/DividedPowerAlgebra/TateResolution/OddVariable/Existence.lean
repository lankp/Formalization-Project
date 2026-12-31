/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/OddVariable/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Uniqueness
import all Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Uniqueness

/-!
# The divided powers of the algebra with an odd variable

Let $A$ be strictly graded-commutative with divided powers $\gamma$ on its positive even part, and
$T$ of odd degree $d$. There are unique divided powers of $A\langle T \rangle$ that extend
$\gamma$. They satisfy $\gamma_n(x + yT) = \gamma_n(x) + \gamma_{n-1}(x) y T$ for $x$ positive
even and $y$ odd.

## Main definitions

* `DividedPowers.TateResolution.oddVariableDividedPowerStructure`: the divided powers of
  $A\langle T \rangle$.

## Main results

* `DividedPowers.TateResolution.existsUnique_oddVariableDividedPowerStructure`: existence and
  uniqueness.
* `DividedPowers.TateResolution.oddVariableDividedPowerStructure_dpow`: the formula for the
  divided powers.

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

variable {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ]

private theorem signRingEquiv_eq_self_of_evenPart (d : ℕ) {x : A} (hx : x ∈ evenPart Aᵢ) :
    signRingEquiv Aᵢ d x = x := by
  induction hx using Submodule.iSup_induction' with
  | mem e x hx =>
    rw [signRingEquiv_of_mem Aᵢ d (2 * e) hx, mul_left_comm, pow_mul, neg_one_sq, one_pow, one_smul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]

private theorem coefficients_symm_mul (d : ℕ) {a b c e : A} (hc : c ∈ evenPart Aᵢ) :
    (coefficients Aᵢ d).symm (a, b) * (coefficients Aᵢ d).symm (c, e) =
      (coefficients Aᵢ d).symm (a * c, a * e + b * c) := by
  apply (coefficients Aᵢ d).injective
  rw [coefficients_mul]
  simp only [LinearEquiv.apply_symm_apply, signRingEquiv_eq_self_of_evenPart d hc]

variable [IsStrictlyGradedComm Aᵢ] (gamma : DividedPowerStructure Aᵢ)

private def dpowPred : ℕ → A → A
  | 0, _ => 0
  | n + 1, a => gamma.dpow n a

private theorem dpowPred_mem_evenPart (n : ℕ) {a : A} (ha : a ∈ positiveEvenPart Aᵢ) :
    dpowPred gamma n a ∈ evenPart Aᵢ := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact dpow_mem_evenPart Aᵢ gamma n ha

private theorem dpow_mul_dpowPred_add (n m : ℕ) {a : A} (ha : a ∈ positiveEvenPart Aᵢ) :
    gamma.dpow n a * dpowPred gamma m a + dpowPred gamma n a * gamma.dpow m a =
      (Nat.choose (n + m) n : A) * dpowPred gamma (n + m) a := by
  rcases n with - | n
  · simp [dpowPred, gamma.dpow_zero ha]
  rcases m with - | m
  · simp [dpowPred, gamma.dpow_zero ha]
  have h : n + 1 + (m + 1) = n + (m + 1) + 1 := by lia
  rw [h, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]
  simp only [dpowPred]
  rw [gamma.dpow_mul ha, gamma.dpow_mul ha, show n + 1 + m = n + (m + 1) by lia]

private theorem dpowPred_add (n : ℕ) {a c : A} (ha : a ∈ positiveEvenPart Aᵢ)
    (hc : c ∈ positiveEvenPart Aᵢ) :
    dpowPred gamma n (a + c) =
      ∑ ij ∈ Finset.antidiagonal n, gamma.dpow ij.1 a * dpowPred gamma ij.2 c := by
  cases n with
  | zero => simp [dpowPred]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [dpowPred, mul_zero, zero_add]
    exact gamma.dpow_add ha hc

private theorem dpowPred_add' (n : ℕ) {a c : A} (ha : a ∈ positiveEvenPart Aᵢ)
    (hc : c ∈ positiveEvenPart Aᵢ) :
    dpowPred gamma n (a + c) =
      ∑ ij ∈ Finset.antidiagonal n, dpowPred gamma ij.1 a * gamma.dpow ij.2 c := by
  rw [add_comm, dpowPred_add gamma n hc ha, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun ij _ ↦ evenPart_mul_comm Aᵢ (dpow_mem_evenPart Aᵢ gamma _ hc) _

private theorem dpowPred_mul_even (n : ℕ) {a b c e : A} (ha : a ∈ evenPart Aᵢ)
    (hc : c ∈ positiveEvenPart Aᵢ) :
    dpowPred gamma (n + 1) (a * c) * (a * e + b * c) =
      a ^ (n + 1) * (dpowPred gamma (n + 1) c * e) +
        (n + 1) • (a ^ n * b) * gamma.dpow (n + 1) c := by
  have hc' := positiveEvenPart_le_evenPart Aᵢ hc
  have hmul : gamma.dpow n (a * c) = a ^ n * gamma.dpow n c := by
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [gamma.dpow_zero hc, gamma.dpow_zero (evenPart_mul_positiveEvenPart Aᵢ ha hc)]
    · exact gamma.dpow_mul_even hn' ha hc
  have hsucc : gamma.dpow n c * c = (n + 1) • gamma.dpow (n + 1) c := by
    have h := gamma.dpow_mul (n := n) (m := 1) hc
    rwa [gamma.dpow_one hc, Nat.choose_succ_self_right, ← nsmul_eq_mul] at h
  simp only [dpowPred, hmul]
  rw [mul_add, mul_assoc (a ^ n), ← mul_assoc _ a,
    evenPart_mul_comm Aᵢ (dpow_mem_evenPart Aᵢ gamma n hc) a, mul_assoc a, ← mul_assoc, ← pow_succ,
    ← evenPart_mul_comm Aᵢ hc' b, mul_assoc (a ^ n), ← mul_assoc _ c b, hsucc, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_assoc (a ^ n) b,
    evenPart_mul_comm Aᵢ (dpow_mem_evenPart Aᵢ gamma _ hc) b]

private theorem uniformBell_succ_succ (n m : ℕ) :
    Nat.uniformBell (n + 1) (m + 1) =
      Nat.uniformBell n (m + 1) * Nat.choose (n * (m + 1) + m) (n * (m + 1)) := by
  rw [Nat.uniformBell_succ_left, mul_comm, Nat.add_succ_sub_one, Nat.add_sub_cancel,
    Nat.choose_symm_add]

private theorem dpowPred_dpow {n m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {a : A}
    (ha : a ∈ positiveEvenPart Aᵢ) :
    dpowPred gamma n (gamma.dpow m a) * dpowPred gamma m a =
      (((n * m).factorial / (n.factorial * m.factorial ^ n) : ℕ) : A) *
        dpowPred gamma (n * m) a := by
  rw [mul_comm n.factorial, ← Nat.uniformBell_eq_div n hm]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h : (n + 1) * (m + 1) = n * (m + 1) + m + 1 := by ring
  simp only [Nat.succ_eq_add_one, h, dpowPred]
  rw [gamma.dpow_dpow_eq_uniformBell_mul hm ha, mul_assoc, gamma.dpow_mul ha, ← mul_assoc,
    uniformBell_succ_succ, Nat.cast_mul]

variable (d : ℕ)

open Classical in
private noncomputable def oddDpow (n : ℕ) (z : OddVariableExtension Aᵢ d) :
    OddVariableExtension Aᵢ d :=
  if z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d) then
    (coefficients Aᵢ d).symm (gamma.dpow n (coefficients Aᵢ d z).1,
      dpowPred gamma n (coefficients Aᵢ d z).1 * (coefficients Aᵢ d z).2)
  else 0

variable {d}

private theorem oddDpow_of_mem {z : OddVariableExtension Aᵢ d}
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) (n : ℕ) :
    oddDpow gamma d n z = (coefficients Aᵢ d).symm (gamma.dpow n (coefficients Aᵢ d z).1,
      dpowPred gamma n (coefficients Aᵢ d z).1 * (coefficients Aᵢ d z).2) :=
  ite_eq_left hz

private theorem oddDpow_zero {z : OddVariableExtension Aᵢ d}
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) (hd_odd : Odd d) :
    oddDpow gamma d 0 z = 1 := by
  rw [oddDpow_of_mem gamma hz, gamma.dpow_zero ((mem_positiveEvenPart_grade_iff hd_odd).mp hz).1,
    dpowPred, zero_mul]
  exact TrivSqZeroExt.inl_one A

private theorem oddDpow_one {z : OddVariableExtension Aᵢ d}
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) (hd_odd : Odd d) :
    oddDpow gamma d 1 z = z := by
  have h := ((mem_positiveEvenPart_grade_iff hd_odd).mp hz).1
  rw [oddDpow_of_mem gamma hz, gamma.dpow_one h, dpowPred, gamma.dpow_zero h, one_mul]
  exact (coefficients Aᵢ d).symm_apply_apply z

private theorem oddDpow_mem {z : OddVariableExtension Aᵢ d} (hd_odd : Odd d)
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) {n : ℕ} (hn : n ≠ 0) :
    oddDpow gamma d n z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d) := by
  obtain ⟨h₁, h₂⟩ := (mem_positiveEvenPart_grade_iff hd_odd).mp hz
  rw [oddDpow_of_mem gamma hz, mem_positiveEvenPart_grade_iff hd_odd, LinearEquiv.apply_symm_apply]
  exact ⟨gamma.dpow_mem hn h₁, evenPart_mul_oddPart_mem Aᵢ (dpowPred_mem_evenPart gamma n h₁) h₂⟩

private theorem oddDpow_mem_grade {z : OddVariableExtension Aᵢ d} (hd_odd : Odd d)
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) {n e : ℕ} (hn : n ≠ 0)
    (he : z ∈ OddVariableExtension.grade Aᵢ d (2 * e)) :
    oddDpow gamma d n z ∈ OddVariableExtension.grade Aᵢ d (2 * n * e) := by
  have h₁ := ((mem_positiveEvenPart_grade_iff hd_odd).mp hz).1
  rw [mem_grade_coefficients_iff] at he
  rw [oddDpow_of_mem gamma hz, mem_grade_coefficients_iff, LinearEquiv.apply_symm_apply]
  refine ⟨gamma.dpow_mem_grade hn h₁ he.1, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hγ : gamma.dpow n (coefficients Aᵢ d z).1 ∈ Aᵢ (2 * n * e) := by
    rcases eq_or_ne n 0 with rfl | hn'
    · simpa [gamma.dpow_zero h₁] using SetLike.one_mem_graded Aᵢ
    · exact gamma.dpow_mem_grade hn' h₁ he.1
  have h₂ := he.2
  by_cases hle : d ≤ 2 * e
  · rw [ite_eq_left hle] at h₂
    have hdeg : 2 * (n + 1) * e = 2 * n * e + 2 * e := by ring
    rw [Nat.succ_eq_add_one, hdeg, ite_eq_left (le_add_left hle), Nat.add_sub_assoc hle]
    exact SetLike.mul_mem_graded hγ h₂
  · rw [ite_eq_right hle, Submodule.mem_bot] at h₂
    rw [h₂, mul_zero]
    exact Submodule.zero_mem _

private theorem oddDpow_mul (hd_odd : Odd d) (n m : ℕ) {z : OddVariableExtension Aᵢ d}
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) :
    oddDpow gamma d n z * oddDpow gamma d m z =
      (Nat.choose (n + m) n : OddVariableExtension Aᵢ d) * oddDpow gamma d (n + m) z := by
  have h₁ := ((mem_positiveEvenPart_grade_iff hd_odd).mp hz).1
  have hm := dpow_mem_evenPart Aᵢ gamma m h₁
  rw [oddDpow_of_mem gamma hz, oddDpow_of_mem gamma hz, oddDpow_of_mem gamma hz,
    coefficients_symm_mul d hm, gamma.dpow_mul h₁, mul_assoc (dpowPred gamma n _),
    ← evenPart_mul_comm Aᵢ hm, ← mul_assoc, ← mul_assoc, ← add_mul,
    dpow_mul_dpowPred_add gamma n m h₁, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← map_nsmul, Prod.smul_mk]

private theorem coefficients_symm_pow {a b : A} (ha : a ∈ evenPart Aᵢ) (n : ℕ) :
    (coefficients Aᵢ d).symm (a, b) ^ (n + 1) =
      (coefficients Aᵢ d).symm (a ^ (n + 1), (n + 1) • (a ^ n * b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, coefficients_symm_mul d ha, ← pow_succ, smul_mul_assoc, mul_assoc,
      ← evenPart_mul_comm Aᵢ ha b, ← mul_assoc, ← pow_succ, ← succ_nsmul']

private theorem oddDpow_mul_even (hd_odd : Odd d) {n : ℕ} (hn : n ≠ 0)
    {x y : OddVariableExtension Aᵢ d} (hx : x ∈ evenPart (OddVariableExtension.grade Aᵢ d))
    (hy : y ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) :
    oddDpow gamma d n (x * y) = x ^ n * oddDpow gamma d n y := by
  rw [oddDpow_of_mem gamma (evenPart_mul_positiveEvenPart _ hx hy), oddDpow_of_mem gamma hy]
  obtain ⟨⟨a, b⟩, rfl⟩ := (coefficients Aᵢ d).symm.surjective x
  obtain ⟨⟨c, e⟩, rfl⟩ := (coefficients Aᵢ d).symm.surjective y
  have ha : a ∈ evenPart Aᵢ := ((mem_evenPart_grade_iff hd_odd).mp hx).1
  have hc : c ∈ positiveEvenPart Aᵢ := ((mem_positiveEvenPart_grade_iff hd_odd).mp hy).1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [coefficients_symm_mul d (positiveEvenPart_le_evenPart Aᵢ hc), LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, Nat.succ_eq_add_one, coefficients_symm_pow ha,
    coefficients_symm_mul d (dpow_mem_evenPart Aᵢ gamma _ hc), gamma.dpow_mul_even hn ha hc,
    dpowPred_mul_even gamma n ha hc]

private theorem oddDpow_mul_odd (hd_odd : Odd d) {n e f : ℕ} (hn : 1 < n)
    {x y : OddVariableExtension Aᵢ d} (hx : x ∈ OddVariableExtension.grade Aᵢ d (2 * e + 1))
    (hy : y ∈ OddVariableExtension.grade Aᵢ d (2 * f + 1)) :
    oddDpow gamma d n (x * y) = 0 := by
  rw [oddDpow_of_mem gamma (oddPart_mul_oddPart_mem _ (Submodule.mem_iSup_of_mem e hx)
    (Submodule.mem_iSup_of_mem f hy)), coefficients_mul]
  rw [mem_grade_coefficients_iff] at hx hy
  generalize coefficients Aᵢ d x = p at *
  generalize coefficients Aᵢ d y = q at *
  have hp : p.2 ∈ evenPart Aᵢ := by
    obtain ⟨k, hk⟩ := hd_odd
    have h := hx.2
    split_ifs at h with hle
    · exact Submodule.mem_iSup_of_mem (e - k)
        ((show 2 * e + 1 - d = 2 * (e - k) by lia) ▸ h)
    · exact (Submodule.mem_bot R).mp h ▸ Submodule.zero_mem _
  have hzero : p.1 * q.1 * (p.2 * q.1) = 0 := by
    have hq : q.1 * q.1 = 0 := (pow_two _).symm.trans (IsStrictlyGradedComm.odd_sq_zero hy.1)
    rw [evenPart_mul_comm Aᵢ hp, mul_assoc, ← mul_assoc q.1, hq, zero_mul, mul_zero]
  have hsign : signRingEquiv Aᵢ d q.1 = -q.1 := by
    rw [signRingEquiv_of_mem Aᵢ d (2 * f + 1) hy.1,
      (hd_odd.mul (odd_two_mul_add_one f)).neg_one_pow, neg_one_smul]
  have hsnd : dpowPred gamma n (p.1 * q.1) * (p.1 * q.2 + p.2 * signRingEquiv Aᵢ d q.1) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [dpowPred, gamma.dpow_one (oddPart_mul_oddPart_mem Aᵢ (Submodule.mem_iSup_of_mem e hx.1)
        (Submodule.mem_iSup_of_mem f hy.1)), hsign, mul_add, mul_neg, mul_neg, hzero,
        odd_mul_mul_same_left hx.1 hy.1, neg_zero, add_zero]
    · rw [dpowPred, gamma.dpow_mul_odd (by lia) hx.1 hy.1, zero_mul]
  rw [gamma.dpow_mul_odd hn hx.1 hy.1, hsnd]
  exact map_zero _

private theorem oddDpow_add (hd_odd : Odd d) (n : ℕ) {x y : OddVariableExtension Aᵢ d}
    (hx : x ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d))
    (hy : y ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) :
    oddDpow gamma d n (x + y) =
      ∑ ij ∈ Finset.antidiagonal n, oddDpow gamma d ij.1 x * oddDpow gamma d ij.2 y := by
  have hx₁ := ((mem_positiveEvenPart_grade_iff hd_odd).mp hx).1
  have hy₁ := ((mem_positiveEvenPart_grade_iff hd_odd).mp hy).1
  rw [oddDpow_of_mem gamma (Submodule.add_mem _ hx hy)]
  simp only [oddDpow_of_mem gamma hx, oddDpow_of_mem gamma hy,
    coefficients_symm_mul d (dpow_mem_evenPart Aᵢ gamma _ hy₁)]
  rw [← map_sum]
  refine congrArg _ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum, map_add]
    exact gamma.dpow_add hx₁ hy₁
  · rw [Prod.snd_sum, map_add, Prod.snd_add, Prod.fst_add, mul_add]
    simp only [Finset.sum_add_distrib]
    rw [add_comm, dpowPred_add gamma n hx₁ hy₁, Finset.sum_mul, ← dpowPred_add gamma n hx₁ hy₁,
      dpowPred_add' gamma n hx₁ hy₁, Finset.sum_mul]
    simp only [mul_assoc, evenPart_mul_comm Aᵢ (dpow_mem_evenPart Aᵢ gamma _ hy₁)]

private theorem oddDpow_dpow (hd_odd : Odd d) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {z : OddVariableExtension Aᵢ d}
    (hz : z ∈ positiveEvenPart (OddVariableExtension.grade Aᵢ d)) :
    oddDpow gamma d n (oddDpow gamma d m z) =
      (((n * m).factorial / (n.factorial * m.factorial ^ n) : ℕ) : OddVariableExtension Aᵢ d) *
        oddDpow gamma d (n * m) z := by
  have h₁ := ((mem_positiveEvenPart_grade_iff hd_odd).mp hz).1
  rw [oddDpow_of_mem gamma (oddDpow_mem gamma hd_odd hz hm), oddDpow_of_mem gamma hz,
    oddDpow_of_mem gamma hz, LinearEquiv.apply_symm_apply, gamma.dpow_dpow hm hn h₁, ← mul_assoc,
    dpowPred_dpow gamma hm hn h₁, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← map_nsmul, Prod.smul_mk]

private noncomputable def canonicalOddDividedPowerStructure (hd_odd : Odd d) :
    DividedPowerStructure (OddVariableExtension.grade Aᵢ d) where
  dpow := oddDpow gamma d
  dpow_null hz := ite_eq_right hz
  dpow_zero hz := oddDpow_zero gamma hz hd_odd
  dpow_one hz := oddDpow_one gamma hz hd_odd
  dpow_mem hn hz := oddDpow_mem gamma hd_odd hz hn
  dpow_mem_grade hn hz he := oddDpow_mem_grade gamma hd_odd hz hn he
  dpow_mul {m n _} hz := oddDpow_mul gamma hd_odd n m hz
  dpow_mul_even hn hx hy := oddDpow_mul_even gamma hd_odd hn hx hy
  dpow_mul_odd hn hx hy := oddDpow_mul_odd gamma hd_odd hn hx hy
  dpow_add {n _ _} hx hy := oddDpow_add gamma hd_odd n hx hy
  dpow_dpow hm hn hz := oddDpow_dpow gamma hd_odd hm hn hz

private theorem canonicalOddDividedPowerStructure_isExtension (hd_odd : Odd d) :
    IsOddVariableDividedPowerExtension Aᵢ d gamma
      (canonicalOddDividedPowerStructure gamma hd_odd) := by
  intro n x hx
  refine (oddDpow_of_mem gamma (inclusion_mem_positiveEvenPart hd_odd hx) n).trans ?_
  rw [coefficients_inclusion, mul_zero]
  exact (LinearEquiv.symm_apply_eq _).mpr (coefficients_inclusion Aᵢ d _).symm

/-- For $T$ of odd degree there are unique divided powers of $A\langle T \rangle$ that extend
those of $A$. -/
@[stacks 09PH "existence and uniqueness"]
theorem existsUnique_oddVariableDividedPowerStructure
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    (gamma : DividedPowerStructure Aᵢ) (d : ℕ) (hd : 0 < d) (hd_odd : Odd d) :
    ∃! delta : DividedPowerStructure (OddVariableExtension.grade Aᵢ d),
      IsOddVariableDividedPowerExtension Aᵢ d gamma delta := by
  have := hd
  exact ⟨canonicalOddDividedPowerStructure gamma hd_odd,
    canonicalOddDividedPowerStructure_isExtension gamma hd_odd,
    fun _ hdelta ↦ oddVariableDividedPowerStructure_unique hd_odd hdelta
      (canonicalOddDividedPowerStructure_isExtension gamma hd_odd)⟩

/-- The divided powers of $A\langle T \rangle$ for a variable $T$ of odd degree. -/
noncomputable def oddVariableDividedPowerStructure
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    (gamma : DividedPowerStructure Aᵢ) (d : ℕ) (hd : 0 < d) (hd_odd : Odd d) :
    DividedPowerStructure (OddVariableExtension.grade Aᵢ d) :=
  (existsUnique_oddVariableDividedPowerStructure Aᵢ gamma d hd hd_odd).choose

/-- The divided powers of $A\langle T \rangle$ extend those of $A$. -/
theorem oddVariableDividedPowerStructure_isExtension
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    (gamma : DividedPowerStructure Aᵢ) (d : ℕ) (hd : 0 < d) (hd_odd : Odd d) :
    IsOddVariableDividedPowerExtension Aᵢ d gamma
      (oddVariableDividedPowerStructure Aᵢ gamma d hd hd_odd) :=
  (existsUnique_oddVariableDividedPowerStructure Aᵢ gamma d hd hd_odd).choose_spec.1

/-- The formula $\gamma_n(x + yT) = \gamma_n(x) + \gamma_{n-1}(x) y T$ for $n > 0$, a positive
even $x$ and an odd $y$. -/
@[stacks 09PH "divided power formula"]
theorem oddVariableDividedPowerStructure_dpow
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    (gamma : DividedPowerStructure Aᵢ) (d : ℕ) (hd : 0 < d) (hd_odd : Odd d)
    (n : ℕ) (hn : n ≠ 0) (x y : A) (hx : x ∈ positiveEvenPart Aᵢ)
    (hy : y ∈ oddPart Aᵢ) :
    (oddVariableDividedPowerStructure Aᵢ gamma d hd hd_odd).dpow n
        (inclusion Aᵢ d x + inclusion Aᵢ d y * generator Aᵢ d) =
      inclusion Aᵢ d (gamma.dpow n x) +
        inclusion Aᵢ d (gamma.dpow (n - 1) x * y) * generator Aᵢ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact dpow_inclusion_add_oddFormula hd_odd
    (oddVariableDividedPowerStructure_isExtension Aᵢ gamma d hd hd_odd) m hx hy

end OddDividedPowers

end DividedPowers.TateResolution
