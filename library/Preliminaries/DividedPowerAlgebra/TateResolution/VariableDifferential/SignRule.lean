/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/OddExtensionUnique.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the lemmas on signs, stated without
homogeneous elements; new proofs.
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension

/-!
# The sign automorphism and graded derivations

Let $\sigma$ be the automorphism of a graded algebra with $\sigma(x) = (-1)^i x$ for $x$ of degree
$i$. A graded derivation $d$ satisfies $d(xy) = d(x)y + \sigma(x)d(y)$ and
$d\sigma = -\sigma d$.

## Main results

* `DividedPowers.TateResolution.differential_mul_sign`: the Leibniz rule for arbitrary elements.
* `DividedPowers.TateResolution.IsGradedDerivation.map_dpow_add`,
  `DividedPowers.TateResolution.IsGradedDerivation.map_dpow_mul`: the elements $x$ with
  $d(\gamma_{n + 1}(x)) = d(x)\gamma_n(x)$ for all $n$ are stable under sums and under
  multiplication by even elements.

## References

* [Stacks Project, Tag 09PJ](https://stacks.math.columbia.edu/tag/09PJ)
* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The sign automorphism is $R$-linear. -/
theorem signRingHom_smul (q : ℕ) (r : R) (a : A) :
    signRingHom 𝒜 q (r • a) = r • signRingHom 𝒜 q a := by
  rw [Algebra.smul_def, map_mul, signRingHom_of_mem 𝒜 q 0 (SetLike.algebraMap_mem_graded 𝒜 r),
    mul_zero, pow_zero, one_smul, Algebra.smul_def]

/-- The sign automorphism as an $R$-linear map. -/
noncomputable def gradingSignLinearMap (q : ℕ) : A →ₗ[R] A where
  toFun := signRingHom 𝒜 q
  map_add' := map_add _
  map_smul' := signRingHom_smul 𝒜 q

/-- The sign automorphism preserves degrees. -/
theorem signRingHom_mem (q m : ℕ) {a : A} (ha : a ∈ 𝒜 m) : signRingHom 𝒜 q a ∈ 𝒜 m :=
  signRingHom_of_mem 𝒜 q m ha ▸ (𝒜 m).smul_mem _ ha

/-- A degree-preserving homomorphism commutes with the sign automorphisms. -/
theorem algHom_signRingHom {C : Type*} [Ring C] [Algebra R C] (𝒞 : ℕ → Submodule R C)
    [GradedAlgebra 𝒞] (ι : A →ₐ[R] C) (hι : ∀ (m : ℕ) (a : A), a ∈ 𝒜 m → ι a ∈ 𝒞 m) (q : ℕ)
    (a : A) : ι (signRingHom 𝒜 q a) = signRingHom 𝒞 q (ι a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous m a =>
    rw [signRingHom_of_mem 𝒜 q m a.2, signRingHom_of_mem 𝒞 q m (hι m _ a.2), map_smul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The sign automorphism depends only on the parity of the degree of the variable. -/
theorem signRingHom_eq_of_odd {q : ℕ} (hq : Odd q) : signRingHom 𝒜 q = signRingHom 𝒜 1 := by
  ext a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rw [signRingHom_of_mem 𝒜 q _ a.2, signRingHom_of_mem 𝒜 1 _ a.2, pow_mul, pow_mul,
      hq.neg_one_pow, pow_one]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The sign automorphism multiplies an element of degree $i$ by $(-1)^i$. -/
theorem signRingHom_one_of_mem {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    signRingHom 𝒜 1 a = (-1 : R) ^ i • a := by
  rw [signRingHom_of_mem 𝒜 1 i ha, one_mul]

/-- The sign automorphism fixes the even part. -/
theorem signRingHom_eq_self_evenPart {a : A} (ha : a ∈ evenPart 𝒜) : signRingHom 𝒜 1 a = a := by
  induction ha using Submodule.iSup_induction' with
  | mem i a ha => rw [signRingHom_one_of_mem 𝒜 ha, (even_two_mul i).neg_one_pow, one_smul]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]

/-- The sign automorphism is multiplication by $-1$ on the odd part. -/
theorem signRingHom_eq_neg_oddPart {a : A} (ha : a ∈ oddPart 𝒜) : signRingHom 𝒜 1 a = -a := by
  induction ha using Submodule.iSup_induction' with
  | mem i a ha =>
    rw [signRingHom_one_of_mem 𝒜 ha, (odd_two_mul_add_one i).neg_one_pow, neg_one_smul]
  | zero => rw [map_zero, neg_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, neg_add]

/-- For $f$ odd $fb = \sigma(b)f$. -/
theorem oddPart_mul_eq_signRingHom_mul [IsStrictlyGradedComm 𝒜] {f : A} (hf : f ∈ oddPart 𝒜)
    (b : A) : f * b = signRingHom 𝒜 1 b * f := by
  induction hf using Submodule.iSup_induction' with
  | mem i f hf =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous j b =>
      rw [signRingHom_one_of_mem 𝒜 b.2, IsStrictlyGradedComm.graded_comm (R := R) hf b.2, pow_mul,
        (odd_two_mul_add_one i).neg_one_pow, smul_mul_assoc]
    | add b c hb hc => rw [mul_add, map_add, add_mul, hb, hc]
  | zero => simp
  | add f g _ _ hf hg => rw [add_mul, mul_add, hf, hg]

/-- An element of the odd part has square zero. -/
theorem mul_self_eq_zero_of_mem_oddPart [IsStrictlyGradedComm 𝒜] {a : A} (ha : a ∈ oddPart 𝒜) :
    a * a = 0 := by
  induction ha using Submodule.iSup_induction' with
  | mem i a ha => exact mul_self_eq_zero_of_mem_odd 𝒜 _ (odd_two_mul_add_one i) ha
  | zero => exact zero_mul 0
  | add a b ha hb iha ihb =>
    rw [add_mul, mul_add, mul_add, iha, ihb, oddPart_mul_eq_signRingHom_mul 𝒜 ha b,
      signRingHom_eq_neg_oddPart 𝒜 hb, zero_add, add_zero, neg_mul, neg_add_cancel]

section Derivation

variable (D : A →ₗ[R] A) [IsGradedDerivation 𝒜 D]

/-- The Leibniz rule $d(ab) = d(a)b + \sigma(a)d(b)$. -/
theorem differential_mul_sign (a b : A) : D (a * b) = D a * b + signRingHom 𝒜 1 a * D b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous b =>
      rw [signRingHom_one_of_mem 𝒜 a.2, smul_mul_assoc]
      exact IsGradedDerivation.leibniz a.2 b.2
    | add b c hb hc =>
      simp only [mul_add, map_add, hb, hc]
      abel
  | add a c ha hc =>
    simp only [add_mul, map_add, ha, hc]
    abel

namespace IsGradedDerivation

include 𝒜 in
/-- A graded derivation vanishes at the unit. -/
theorem map_one_eq_zero : D 1 = 0 :=
  d_grade_zero (𝒜 := 𝒜) (SetLike.one_mem_graded 𝒜)

/-- A graded derivation anticommutes with the sign automorphism. -/
theorem map_signRingHom (a : A) : D (signRingHom 𝒜 1 a) = -signRingHom 𝒜 1 (D a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    cases i with
    | zero => rw [signRingHom_one_of_mem 𝒜 a.2, map_smul, d_grade_zero a.2]; simp
    | succ i =>
      rw [signRingHom_one_of_mem 𝒜 a.2, map_smul, signRingHom_one_of_mem 𝒜 (d_mem a.2), pow_succ,
        mul_neg_one, neg_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]

/-- A graded derivation maps the positive even part to the odd part. -/
theorem mem_oddPart {a : A} (ha : a ∈ positiveEvenPart 𝒜) : D a ∈ oddPart 𝒜 := by
  induction ha using Submodule.iSup_induction' with
  | mem i a ha => exact Submodule.mem_iSup_of_mem i (d_mem ha)
  | zero => exact (map_zero D).symm ▸ Submodule.zero_mem _
  | add a b _ _ ha hb => exact map_add D a b ▸ Submodule.add_mem _ ha hb

/-- The Leibniz rule $d(ab) = d(a)b + a\,d(b)$ for $a$ even. -/
theorem map_evenPart_mul {a : A} (ha : a ∈ evenPart 𝒜) (b : A) : D (a * b) = D a * b + a * D b := by
  rw [differential_mul_sign 𝒜 D, signRingHom_eq_self_evenPart 𝒜 ha]

variable [IsStrictlyGradedComm 𝒜]

/-- For $a$ even $d(a^{n + 1}) = (n + 1)a^n d(a)$. -/
theorem map_pow_succ {a : A} (ha : a ∈ evenPart 𝒜) (n : ℕ) :
    D (a ^ (n + 1)) = (n + 1) • (a ^ n * D a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_evenPart_mul 𝒜 D (evenPart_pow_mem 𝒜 ha _), ih, smul_mul_assoc, mul_assoc,
      ← evenPart_mul_comm 𝒜 ha, ← mul_assoc, ← pow_succ, succ_nsmul _ (n + 1)]

variable {𝒜} (γ : DividedPowerStructure 𝒜)

/-- If $d(\gamma_{n + 1}(x)) = d(x)\gamma_n(x)$ for all $n$ and similarly for $y$, then also for
$x + y$. -/
theorem map_dpow_add {x y : A} (hx : x ∈ positiveEvenPart 𝒜) (hy : y ∈ positiveEvenPart 𝒜)
    (hDx : ∀ n, D (γ.dpow (n + 1) x) = D x * γ.dpow n x)
    (hDy : ∀ n, D (γ.dpow (n + 1) y) = D y * γ.dpow n y) (n : ℕ) :
    D (γ.dpow (n + 1) (x + y)) = D (x + y) * γ.dpow n (x + y) := by
  have hterm (p : ℕ × ℕ) : D (γ.dpow p.1 x * γ.dpow p.2 y) =
      D (γ.dpow p.1 x) * γ.dpow p.2 y + γ.dpow p.1 x * D (γ.dpow p.2 y) :=
    map_evenPart_mul 𝒜 D (dpow_mem_evenPart 𝒜 γ p.1 hx) _
  rw [γ.dpow_add hx hy, γ.dpow_add hx hy, map_sum, Finset.sum_congr rfl fun p _ ↦ hterm p,
    Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [γ.dpow_zero hx, γ.dpow_zero hy, map_one_eq_zero 𝒜 D, zero_mul, mul_zero, zero_add,
    hDx, hDy, map_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _)
    (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [← mul_assoc, evenPart_mul_comm 𝒜 (dpow_mem_evenPart 𝒜 γ p.1 hx), mul_assoc]

/-- If $d(\gamma_{n + 1}(x)) = d(x)\gamma_n(x)$ for all $n$, then also for $ax$ with $a$ even. -/
theorem map_dpow_mul {a x : A} (ha : a ∈ evenPart 𝒜) (hx : x ∈ positiveEvenPart 𝒜)
    (hDx : ∀ n, D (γ.dpow (n + 1) x) = D x * γ.dpow n x) (n : ℕ) :
    D (γ.dpow (n + 1) (a * x)) = D (a * x) * γ.dpow n (a * x) := by
  have hpow : γ.dpow n (a * x) = a ^ n * γ.dpow n x := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [γ.dpow_zero hx, γ.dpow_zero (evenPart_mul_positiveEvenPart 𝒜 ha hx), pow_zero, one_mul]
    · exact γ.dpow_mul_even hn ha hx
  have hmul : x * γ.dpow n x = (n + 1) • γ.dpow (n + 1) x := by
    simpa [γ.dpow_one hx, add_comm 1 n] using γ.dpow_mul (m := n) (n := 1) hx
  have hcomm (z : A) : z * (a ^ n * γ.dpow n x) = a ^ n * (z * γ.dpow n x) := by
    rw [← mul_assoc, ← evenPart_mul_comm 𝒜 (evenPart_pow_mem 𝒜 ha n), mul_assoc]
  rw [γ.dpow_mul_even n.succ_ne_zero ha hx, map_evenPart_mul 𝒜 D (evenPart_pow_mem 𝒜 ha _),
    map_evenPart_mul 𝒜 D ha, map_pow_succ 𝒜 D ha, hDx, hpow, hcomm, add_mul, mul_assoc (D a), hmul]
  simp only [mul_add, mul_smul_comm, smul_mul_assoc, pow_succ, mul_assoc]

end IsGradedDerivation

end Derivation

end DividedPowers.TateResolution
