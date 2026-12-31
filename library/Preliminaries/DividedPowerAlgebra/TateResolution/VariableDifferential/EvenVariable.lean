/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/EvenPolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the compatibility with divided
powers, from ExistsUnique; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Structure
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.SignRule

/-!
# The differential for a variable of even degree

Let $d_A$ be a graded derivation of $A$ compatible with divided powers, $T$ a divided power variable
of even degree $d$ and $f \in A_{d - 1}$. Then
$aT^{(n)} \mapsto d_A(a)T^{(n)} + \sigma(a)fT^{(n - 1)}$ is a graded derivation of
$A\langle T \rangle$ compatible with divided powers. It has square zero if $d_A$ has and
$d_A(f) = 0$.

## Main definitions

* `DividedPowers.TateResolution.evenPolynomialDifferential`: this derivation.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open EvenVariableAlgebra

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (f : A)

/-- The map $a \mapsto d_A(a)T^{(n)} + \sigma(a)fT^{(n - 1)}$, without the second term for
$n = 0$. -/
noncomputable def evenCoefficientDifferential (n : ℕ) : A →ₗ[R] EvenVariableAlgebra A :=
  (monomialLinearMap (R := R) n).comp dA +
    if n = 0 then 0 else
      (monomialLinearMap (R := R) (n - 1)).comp
        ((LinearMap.mulRight R f).comp (gradingSignLinearMap 𝒜 1))

/-- The map $aT^{(n)} \mapsto d_A(a)T^{(n)} + \sigma(a)fT^{(n - 1)}$ on $A\langle T \rangle$. -/
noncomputable def evenPolynomialDifferential :
    EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A :=
  (Finsupp.lsum R (evenCoefficientDifferential 𝒜 dA f)).comp
    ({ toFun := EvenVariableAlgebra.coeff
       map_add' := coeff_add
       map_smul' := coeff_smul } : EvenVariableAlgebra A →ₗ[R] ℕ →₀ A)

/-- The differential of $aT^{(n)}$ is $d_A(a)T^{(n)} + \sigma(a)fT^{(n - 1)}$. -/
theorem evenPolynomialDifferential_monomial (n : ℕ) (a : A) :
    evenPolynomialDifferential 𝒜 dA f (monomial n a) =
      monomial n (dA a) + if n = 0 then 0 else monomial (n - 1) (signRingHom 𝒜 1 a * f) := by
  cases n <;> simp [evenPolynomialDifferential, evenCoefficientDifferential, gradingSignLinearMap]

private theorem evenPolynomialDifferential_monomial_succ (n : ℕ) (a : A) :
    evenPolynomialDifferential 𝒜 dA f (monomial (n + 1) a) =
      monomial (n + 1) (dA a) + monomial n (signRingHom 𝒜 1 a * f) := by
  rw [evenPolynomialDifferential_monomial, ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel]

/-- The differential of $A\langle T \rangle$ extends that of $A$. -/
theorem evenPolynomialDifferential_inclusion (a : A) :
    evenPolynomialDifferential 𝒜 dA f (coeffEmbedding a) = coeffEmbedding (dA a) := by
  simpa using evenPolynomialDifferential_monomial 𝒜 dA f 0 a

/-- The coefficient of $T^{(n)}$ in the differential of $\sum_n a_nT^{(n)}$ is
$d_A(a_n) + \sigma(a_{n + 1})f$. -/
theorem evenPolynomialDifferential_coeff (x : EvenVariableAlgebra A) (n : ℕ) :
    (evenPolynomialDifferential 𝒜 dA f x).coeff n =
      dA (x.coeff n) + signRingHom 𝒜 1 (x.coeff (n + 1)) * f := by
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add m a y hy =>
    rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hy,
      map_add dA, map_add (signRingHom 𝒜 1), add_mul, add_add_add_comm]
    congr 1
    cases m with
    | zero => simp [evenPolynomialDifferential_monomial, Finsupp.single_apply, apply_ite dA]
    | succ m =>
      rw [evenPolynomialDifferential_monomial_succ]
      simp [Finsupp.single_apply, apply_ite dA, apply_ite (signRingHom 𝒜 1), ite_mul]

omit [GradedAlgebra 𝒜] in
private theorem mem_oddPart_of_even {d : ℕ} (hd : 0 < d) (hd_even : Even d) {f : A}
    (hf : f ∈ 𝒜 (d - 1)) : f ∈ oddPart 𝒜 := by
  obtain ⟨k, rfl⟩ := hd_even
  exact Submodule.mem_iSup_of_mem (k - 1) (by rwa [show 2 * (k - 1) + 1 = k + k - 1 by lia])

section GradedDerivation

variable {d : ℕ} {f} [IsStrictlyGradedComm 𝒜] [IsGradedDerivation 𝒜 dA]

omit [IsStrictlyGradedComm 𝒜] in
/-- The differential of $A\langle T \rangle$ maps $T$ to $f$. -/
theorem evenPolynomialDifferential_generator :
    evenPolynomialDifferential 𝒜 dA f (monomial 1 1) = coeffEmbedding f := by
  rw [evenPolynomialDifferential_monomial_succ 𝒜 dA f 0, IsGradedDerivation.map_one_eq_zero 𝒜 dA]
  simp

private theorem evenPolynomialDifferential_monomial_mul_monomial (hf : f ∈ oddPart 𝒜) (n m : ℕ)
    (a b : A) : evenPolynomialDifferential 𝒜 dA f (monomial n a * monomial m b) =
      evenPolynomialDifferential 𝒜 dA f (monomial n a) * monomial m b +
        monomial n (signRingHom 𝒜 1 a) * evenPolynomialDifferential 𝒜 dA f (monomial m b) := by
  have hD (C : ℕ) : dA (C • (a * b)) = C • (dA a * b) + C • (signRingHom 𝒜 1 a * dA b) := by
    rw [map_nsmul, differential_mul_sign 𝒜 dA, smul_add]
  have hσ (C : ℕ) : signRingHom 𝒜 1 (C • (a * b)) * f = C • (signRingHom 𝒜 1 a * (f * b)) := by
    rw [map_nsmul, map_mul, smul_mul_assoc, mul_assoc, oddPart_mul_eq_signRingHom_mul 𝒜 hf]
  have hm (n m : ℕ) (a : A) : monomial n a * monomial m (signRingHom 𝒜 1 b * f) =
      monomial (n + m) ((n + m).choose n • (a * (f * b))) := by
    rw [monomial_mul_monomial, oddPart_mul_eq_signRingHom_mul 𝒜 hf]
  rw [monomial_mul_monomial]
  rcases n with _ | n <;> rcases m with _ | m
  · simp [evenPolynomialDifferential_monomial, differential_mul_sign 𝒜 dA]
  · rw [← add_assoc, evenPolynomialDifferential_monomial_succ,
      evenPolynomialDifferential_monomial_succ, mul_add, hm, hσ, hD]
    simp [evenPolynomialDifferential_monomial, add_assoc]
  · rw [Nat.add_right_comm n 1 0, evenPolynomialDifferential_monomial_succ,
      evenPolynomialDifferential_monomial_succ, hσ, hD]
    simp [evenPolynomialDifferential_monomial, add_mul, mul_assoc]
    abel
  · have hC : (n + (m + 1) + 1).choose (n + 1) =
        (n + (m + 1)).choose n + (n + (m + 1)).choose (n + 1) := Nat.choose_succ_succ' _ _
    rw [Nat.add_right_comm n 1 (m + 1), evenPolynomialDifferential_monomial_succ,
      evenPolynomialDifferential_monomial_succ, evenPolynomialDifferential_monomial_succ, mul_add,
      hm, add_mul, hσ, hD, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
      Nat.add_right_comm n 1 (m + 1), Nat.add_right_comm n 1 m, add_assoc n m 1, hC,
      add_smul _ _ (signRingHom 𝒜 1 a * (f * b)), monomial_add, monomial_add, mul_assoc _ f b]
    abel

private theorem evenPolynomialDifferential_monomial_mul (hf : f ∈ oddPart 𝒜) (n : ℕ) (a : A)
    (y : EvenVariableAlgebra A) : evenPolynomialDifferential 𝒜 dA f (monomial n a * y) =
      evenPolynomialDifferential 𝒜 dA f (monomial n a) * y +
        monomial n (signRingHom 𝒜 1 a) * evenPolynomialDifferential 𝒜 dA f y := by
  induction y using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add m b y hy =>
    rw [mul_add, map_add, map_add, hy, evenPolynomialDifferential_monomial_mul_monomial 𝒜 dA hf,
      mul_add, mul_add]
    abel

omit [IsStrictlyGradedComm 𝒜] in
private theorem evenPolynomialDifferential_mem (hd : 0 < d) (hf : f ∈ 𝒜 (d - 1)) {m : ℕ}
    {x : EvenVariableAlgebra A} (hx : x ∈ grade 𝒜 d (m + 1)) :
    evenPolynomialDifferential 𝒜 dA f x ∈ grade 𝒜 d m := by
  refine homogeneous_induction_on hx ?_ (fun n a hn ha ↦ ?_)
    fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy
  · rw [map_zero]
    exact Submodule.zero_mem _
  rw [evenPolynomialDifferential_monomial]
  refine Submodule.add_mem _ ?_ ?_
  · rcases hn.eq_or_lt with h | h
    · rw [IsGradedDerivation.d_grade_zero (𝒜 := 𝒜) (by rwa [h, Nat.sub_self] at ha), monomial_zero]
      exact Submodule.zero_mem _
    · rw [show m + 1 - n * d = m - n * d + 1 by lia] at ha
      simpa only [Nat.sub_add_cancel (Nat.le_of_lt_succ h)] using
        monomial_mem_grade 𝒜 d n _ (IsGradedDerivation.d_mem ha)
  · cases n with
    | zero => exact Submodule.zero_mem _
    | succ n =>
      rw [ite_eq_right n.succ_ne_zero, signRingHom_one_of_mem 𝒜 ha, smul_mul_assoc, Nat.succ_mul,
        Nat.add_sub_cancel]
      rw [Nat.succ_mul] at hn ha
      have h := monomial_mem_grade 𝒜 d n _ (Submodule.smul_mem _ ((-1 : R) ^ (m + 1 - (n * d + d)))
        (SetLike.mul_mem_graded ha hf))
      rwa [show m + 1 - (n * d + d) + (d - 1) + n * d = m by lia] at h

/-- The differential of $A\langle T \rangle$ is a graded derivation. -/
theorem evenPolynomialDifferential_isGradedDerivation [hd_even : Fact (Even d)] (hd : 0 < d)
    (hf : f ∈ 𝒜 (d - 1)) :
    IsGradedDerivation (grade 𝒜 d) (evenPolynomialDifferential 𝒜 dA f) where
  d_grade_zero {x} hx := by
    refine homogeneous_induction_on hx (map_zero _) (fun n a hn ha ↦ ?_)
      fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero]
    obtain rfl : n = 0 := by
      by_contra h
      exact (Nat.mul_pos (Nat.pos_of_ne_zero h) hd).not_ge hn
    rw [evenPolynomialDifferential_monomial,
      IsGradedDerivation.d_grade_zero (𝒜 := 𝒜) (by simpa using ha)]
    simp
  d_mem := evenPolynomialDifferential_mem 𝒜 dA hd hf
  leibniz {i j x y} hx _ := by
    refine homogeneous_induction_on hx (by simp) (fun n a hn ha ↦ ?_) fun x x' _ _ hx hx' ↦ ?_
    · have hpow : (-1 : R) ^ i = (-1 : R) ^ (i - n * d) := by
        rw [← Nat.sub_add_cancel hn, pow_add, (hd_even.out.mul_left n).neg_one_pow, mul_one,
          Nat.add_sub_cancel]
      rw [evenPolynomialDifferential_monomial_mul 𝒜 dA (mem_oddPart_of_even 𝒜 hd hd_even.out hf),
        signRingHom_one_of_mem 𝒜 ha, ← smul_mul_assoc, smul_monomial, hpow]
    · rw [add_mul, map_add, hx, hx', map_add, add_mul, add_mul, smul_add]
      abel

end GradedDerivation

variable {d : ℕ} [hd_even : Fact (Even d)] {f} [IsStrictlyGradedComm 𝒜]

/-- For a cycle $f$ the algebra $A\langle T \rangle$ is a differential graded algebra. -/
theorem evenPolynomialDifferential_isDGA [IsDifferentialGradedAlgebra 𝒜 dA] (hd : 0 < d)
    (hf : f ∈ 𝒜 (d - 1)) (hf_cycle : dA f = 0) :
    IsDifferentialGradedAlgebra (grade 𝒜 d) (evenPolynomialDifferential 𝒜 dA f) := by
  have := evenPolynomialDifferential_isGradedDerivation 𝒜 dA hd hf
  have hodd := mem_oddPart_of_even 𝒜 hd hd_even.out hf
  refine IsGradedDerivation.of_d_sq_zero _ _ fun x ↦
    EvenVariableAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  simp only [evenPolynomialDifferential_coeff, map_add, map_mul, differential_mul_sign 𝒜 dA,
    hf_cycle, IsGradedDerivation.map_signRingHom 𝒜 dA, signRingHom_involutive 𝒜 1 _,
    IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜), signRingHom_eq_neg_oddPart 𝒜 hodd, add_mul,
    mul_assoc, neg_mul, mul_self_eq_zero_of_mem_oddPart 𝒜 hodd]
  simp

variable [IsGradedDerivation 𝒜 dA]

private theorem map_dpow_monomial_one (γ : DividedPowerStructure 𝒜) (hd : 0 < d) {i : ℕ}
    (hi : 0 < i) (n : ℕ) : evenPolynomialDifferential 𝒜 dA f
        ((evenVariableDividedPowerStructure d hd γ).dpow (n + 1) (monomial i (1 : A))) =
      evenPolynomialDifferential 𝒜 dA f (monomial i (1 : A)) *
        (evenVariableDividedPowerStructure d hd γ).dpow n (monomial i (1 : A)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hC : dividedPowerMonomialCoefficient (n + 1) (i + 1) =
      (i + n * (i + 1)).choose i * dividedPowerMonomialCoefficient n (i + 1) := by
    have h (n : ℕ) : dividedPowerMonomialCoefficient n (i + 1) = n.uniformBell (i + 1) := by
      rw [Nat.uniformBell_eq_div n i.succ_ne_zero, mul_comm _ n.factorial]
    rw [h, h, Nat.uniformBell_succ_left, Nat.add_sub_cancel, ← add_assoc, Nat.add_sub_cancel,
      add_comm i (n * _)]
  rw [dpow_monomial_one d hd γ _ _ hi, dpow_monomial_one d hd γ _ _ hi, hC,
    show (n + 1) * (i + 1) = i + n * (i + 1) + 1 by ring, evenPolynomialDifferential_monomial_succ,
    evenPolynomialDifferential_monomial_succ, map_nsmul, map_nsmul,
    IsGradedDerivation.map_one_eq_zero 𝒜 dA, map_one, smul_zero, monomial_zero, monomial_zero,
    zero_add, zero_add, monomial_mul_monomial, one_mul, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, mul_smul]

private theorem map_dpow_monomial_of_mem (γ : DividedPowerStructure 𝒜)
    [IsCompatibleWithDifferential γ dA] (hd : 0 < d) (hf : f ∈ 𝒜 (d - 1)) {e i : ℕ} {a : A}
    (hle : i * d ≤ 2 * (e + 1)) (ha : a ∈ 𝒜 (2 * (e + 1) - i * d)) (n : ℕ) :
    evenPolynomialDifferential 𝒜 dA f
        ((evenVariableDividedPowerStructure d hd γ).dpow (n + 1) (monomial i a)) =
      evenPolynomialDifferential 𝒜 dA f (monomial i a) *
        (evenVariableDividedPowerStructure d hd γ).dpow n (monomial i a) := by
  have := evenPolynomialDifferential_isGradedDerivation 𝒜 dA hd hf
  set D := evenPolynomialDifferential 𝒜 dA f
  set δ := evenVariableDividedPowerStructure d hd γ
  rcases i.eq_zero_or_pos with rfl | hi
  · have ha' : a ∈ positiveEvenPart 𝒜 := Submodule.mem_iSup_of_mem e (by simpa using ha)
    change D (δ.dpow (n + 1) (coeffEmbedding a)) =
      D (coeffEmbedding a) * δ.dpow n (coeffEmbedding a)
    rw [dpow_coeffEmbedding d hd γ _ ha', dpow_coeffEmbedding d hd γ _ ha',
      evenPolynomialDifferential_inclusion, evenPolynomialDifferential_inclusion,
      IsCompatibleWithDifferential.d_dpow n.succ_ne_zero ha', map_mul, Nat.succ_sub_one]
  · have ha' : (coeffEmbedding a : EvenVariableAlgebra A) ∈ evenPart (grade 𝒜 d) := by
      obtain ⟨q, hq⟩ := hd_even.out
      refine Submodule.mem_iSup_of_mem (e + 1 - i * q)
        ((coeffEmbedding_mem_grade_iff 𝒜 d _ a).2 ?_)
      rwa [Nat.mul_sub, show 2 * (i * q) = i * d by rw [hq]; ring]
    have hT : monomial i (1 : A) ∈ positiveEvenPart (grade 𝒜 d) :=
      mem_positiveEvenPart_of_even _ _ (Nat.mul_pos hi hd) (hd_even.out.mul_left i)
        (monomial_one_mem_grade 𝒜 d i)
    rw [show monomial i a = coeffEmbedding a * monomial i 1 by simp]
    exact IsGradedDerivation.map_dpow_mul D δ ha' hT (map_dpow_monomial_one 𝒜 dA γ hd hi) n

/-- The differential of $A\langle T \rangle$ is compatible with divided powers. -/
theorem evenPolynomialDifferential_compatible (γ : DividedPowerStructure 𝒜)
    [IsCompatibleWithDifferential γ dA] (hd : 0 < d) (hf : f ∈ 𝒜 (d - 1)) :
    IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ)
      (evenPolynomialDifferential 𝒜 dA f) := by
  have := evenPolynomialDifferential_isGradedDerivation 𝒜 dA hd hf
  set D := evenPolynomialDifferential 𝒜 dA f
  set δ := evenVariableDividedPowerStructure d hd γ
  suffices h : ∀ x ∈ positiveEvenPart (grade 𝒜 d), ∀ n, D (δ.dpow (n + 1) x) = D x * δ.dpow n x by
    refine ⟨fun {n x} hn hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact h x hx n
  have hzero (n : ℕ) : D (δ.dpow (n + 1) 0) = D 0 * δ.dpow n 0 := by
    rw [dpow_zero_eq_zero δ n.succ_ne_zero, map_zero, zero_mul]
  intro x hx
  induction hx using Submodule.iSup_induction' with
  | zero => exact hzero
  | add x y hx hy ihx ihy => exact IsGradedDerivation.map_dpow_add D δ hx hy ihx ihy
  | mem e x hx =>
    refine homogeneous_induction_on hx hzero (fun i a hi ha ↦ ?_) fun x y hx hy ihx ihy ↦
      IsGradedDerivation.map_dpow_add D δ (Submodule.mem_iSup_of_mem e hx)
        (Submodule.mem_iSup_of_mem e hy) ihx ihy
    exact map_dpow_monomial_of_mem 𝒜 dA γ hd hf hi ha

end DividedPowers.TateResolution
