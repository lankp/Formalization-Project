/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/OddExtensionLeibniz.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the differential in coefficients;
new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.SignRule
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableLift

/-!
# The differential for a variable of odd degree

Let $d_A$ be a graded derivation of $A$ compatible with divided powers, $T$ a variable of odd
degree $d$ and $f \in A_{d - 1}$. Then $a + bT \mapsto d_A(a) + \sigma(b)f + d_A(b)T$ is a graded
derivation of $A\langle T \rangle$ compatible with divided powers. It has square zero if $d_A$ has
and $d_A(f) = 0$.

## Main definitions

* `DividedPowers.TateResolution.oddExtensionDifferential`: this derivation.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open OddVariableExtension

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (d : ℕ) (f : A)

/-- The map $(a, b) \mapsto (d_A(a) + \sigma(b)f, d_A(b))$ on the coefficients of $a + bT$. -/
noncomputable def oddCoefficientDifferential : A × A →ₗ[R] A × A where
  toFun x := (dA x.1 + signRingHom 𝒜 d x.2 * f, dA x.2)
  map_add' x y := by ext <;> simp [add_mul, add_add_add_comm]
  map_smul' r x := by ext <;> simp [signRingHom_smul]

/-- The map $a + bT \mapsto d_A(a) + \sigma(b)f + d_A(b)T$ on $A\langle T \rangle$. -/
noncomputable def oddExtensionDifferential :
    OddVariableExtension 𝒜 d →ₗ[R] OddVariableExtension 𝒜 d :=
  (coefficients 𝒜 d).symm.toLinearMap.comp
    ((oddCoefficientDifferential 𝒜 dA d f).comp (coefficients 𝒜 d).toLinearMap)

/-- The coefficients of the differential of $a + bT$. -/
theorem oddExtensionDifferential_coefficients (x : OddVariableExtension 𝒜 d) :
    coefficients 𝒜 d (oddExtensionDifferential 𝒜 dA d f x) =
      (dA (coefficients 𝒜 d x).1 + signRingHom 𝒜 d (coefficients 𝒜 d x).2 * f,
        dA (coefficients 𝒜 d x).2) :=
  rfl

/-- The differential of $A\langle T \rangle$ extends that of $A$. -/
theorem oddExtensionDifferential_inclusion (a : A) :
    oddExtensionDifferential 𝒜 dA d f (inclusion 𝒜 d a) = inclusion 𝒜 d (dA a) :=
  (coefficients 𝒜 d).injective (by simp [oddExtensionDifferential_coefficients])

/-- The differential of $A\langle T \rangle$ maps $T$ to $f$. -/
theorem oddExtensionDifferential_generator [IsGradedDerivation 𝒜 dA] :
    oddExtensionDifferential 𝒜 dA d f (generator 𝒜 d) = inclusion 𝒜 d f :=
  (coefficients 𝒜 d).injective (by
    simp [oddExtensionDifferential_coefficients, IsGradedDerivation.map_one_eq_zero 𝒜 dA])

private theorem coefficients_mul_signRingHom (x y : OddVariableExtension 𝒜 d) :
    coefficients 𝒜 d (x * y) = ((coefficients 𝒜 d x).1 * (coefficients 𝒜 d y).1,
      (coefficients 𝒜 d x).1 * (coefficients 𝒜 d y).2 +
        (coefficients 𝒜 d x).2 * signRingHom 𝒜 d (coefficients 𝒜 d y).1) :=
  coefficients_mul 𝒜 d x y

omit [GradedAlgebra 𝒜] in
private theorem mem_evenPart_of_odd {d : ℕ} (hd_odd : Odd d) {f : A} (hf : f ∈ 𝒜 (d - 1)) :
    f ∈ evenPart 𝒜 := by
  obtain ⟨k, rfl⟩ := hd_odd
  exact Submodule.mem_iSup_of_mem k hf

private theorem smul_coefficients {d : ℕ} (hd_odd : Odd d) {i : ℕ} {x : OddVariableExtension 𝒜 d}
    (hx : x ∈ grade 𝒜 d i) :
    (-1 : R) ^ i • (coefficients 𝒜 d x).1 = signRingHom 𝒜 1 (coefficients 𝒜 d x).1 ∧
      (-1 : R) ^ i • (coefficients 𝒜 d x).2 = -signRingHom 𝒜 1 (coefficients 𝒜 d x).2 := by
  obtain ⟨h₁, h₂⟩ := (mem_grade_coefficients_iff 𝒜 d i x).1 hx
  refine ⟨(signRingHom_one_of_mem 𝒜 h₁).symm, ?_⟩
  split_ifs at h₂ with h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel] at h₂
    rw [signRingHom_one_of_mem 𝒜 h₂, pow_add, hd_odd.neg_one_pow, mul_neg_one, neg_smul]
  · rw [(Submodule.mem_bot R).1 h₂, smul_zero, map_zero, neg_zero]

variable {d f}

private theorem oddExtensionDifferential_leibniz [IsStrictlyGradedComm 𝒜]
    [IsGradedDerivation 𝒜 dA] (hd_odd : Odd d) (hf : f ∈ 𝒜 (d - 1)) {i : ℕ}
    {x : OddVariableExtension 𝒜 d} (hx : x ∈ grade 𝒜 d i) (y : OddVariableExtension 𝒜 d) :
    oddExtensionDifferential 𝒜 dA d f (x * y) = oddExtensionDifferential 𝒜 dA d f x * y +
      (-1 : R) ^ i • (x * oddExtensionDifferential 𝒜 dA d f y) := by
  have hfe := mem_evenPart_of_odd 𝒜 hd_odd hf
  obtain ⟨ha, hb⟩ := smul_coefficients 𝒜 hd_odd hx
  refine (coefficients 𝒜 d).injective ?_
  rw [← smul_mul_assoc, map_add]
  simp only [oddExtensionDifferential_coefficients, coefficients_mul_signRingHom, map_smul,
    Prod.smul_fst, Prod.smul_snd, ha, hb, signRingHom_eq_of_odd 𝒜 hd_odd]
  generalize coefficients 𝒜 d x = p, coefficients 𝒜 d y = q
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, differential_mul_sign 𝒜 dA, map_add, map_mul,
      signRingHom_involutive 𝒜 1 _, add_mul, mul_add, mul_assoc, evenPart_mul_comm 𝒜 hfe]
    abel
  · simp only [Prod.snd_add, differential_mul_sign 𝒜 dA, map_add, map_mul,
      IsGradedDerivation.map_signRingHom 𝒜 dA, signRingHom_involutive 𝒜 1 _,
      signRingHom_eq_self_evenPart 𝒜 hfe, add_mul, mul_add, mul_assoc, evenPart_mul_comm 𝒜 hfe,
      neg_mul, mul_neg]
    abel

/-- The differential of $A\langle T \rangle$ is a graded derivation. -/
theorem oddExtensionDifferential_isGradedDerivation [IsStrictlyGradedComm 𝒜]
    [IsGradedDerivation 𝒜 dA] (hd : 0 < d) (hd_odd : Odd d) (hf : f ∈ 𝒜 (d - 1)) :
    IsGradedDerivation (grade 𝒜 d) (oddExtensionDifferential 𝒜 dA d f) where
  d_grade_zero {x} hx := by
    obtain ⟨h₁, h₂⟩ := (mem_grade_coefficients_iff 𝒜 d 0 x).1 hx
    rw [ite_eq_right hd.not_ge, Submodule.mem_bot] at h₂
    refine (coefficients 𝒜 d).injective ?_
    rw [oddExtensionDifferential_coefficients, h₂, IsGradedDerivation.d_grade_zero h₁]
    simp
  d_mem {n x} hx := by
    obtain ⟨h₁, h₂⟩ := (mem_grade_coefficients_iff 𝒜 d (n + 1) x).1 hx
    rw [mem_grade_coefficients_iff, oddExtensionDifferential_coefficients]
    refine ⟨Submodule.add_mem _ (IsGradedDerivation.d_mem h₁) ?_, ?_⟩ <;> split_ifs at h₂ with h
    · rw [signRingHom_of_mem 𝒜 d _ h₂, smul_mul_assoc]
      have h := SetLike.mul_mem_graded h₂ hf
      rw [show n + 1 - d + (d - 1) = n by lia] at h
      exact Submodule.smul_mem _ _ h
    · rw [(Submodule.mem_bot R).1 h₂, map_zero, zero_mul]
      exact Submodule.zero_mem _
    · split_ifs with h'
      · exact IsGradedDerivation.d_mem (𝒜 := 𝒜) (by rwa [← Nat.sub_add_comm h'])
      · exact IsGradedDerivation.d_grade_zero (𝒜 := 𝒜) (by rwa [show n + 1 - d = 0 by lia] at h₂)
    · have h₀ : dA (coefficients 𝒜 d x).2 = 0 := by rw [(Submodule.mem_bot R).1 h₂, map_zero]
      exact h₀ ▸ Submodule.zero_mem (if d ≤ n then 𝒜 (n - d) else ⊥)
  leibniz hx _ := oddExtensionDifferential_leibniz 𝒜 dA hd_odd hf hx _

/-- For a cycle $f$ the algebra $A\langle T \rangle$ is a differential graded algebra. -/
theorem oddExtensionDifferential_isDGA [IsStrictlyGradedComm 𝒜]
    [IsDifferentialGradedAlgebra 𝒜 dA] (hd : 0 < d) (hd_odd : Odd d) (hf : f ∈ 𝒜 (d - 1))
    (hf_cycle : dA f = 0) :
    IsDifferentialGradedAlgebra (grade 𝒜 d) (oddExtensionDifferential 𝒜 dA d f) := by
  have := oddExtensionDifferential_isGradedDerivation 𝒜 dA hd hd_odd hf
  refine IsGradedDerivation.of_d_sq_zero _ _ fun x ↦ (coefficients 𝒜 d).injective ?_
  simp only [oddExtensionDifferential_coefficients, map_add, map_zero,
    signRingHom_eq_of_odd 𝒜 hd_odd, differential_mul_sign 𝒜 dA, hf_cycle,
    IsGradedDerivation.map_signRingHom 𝒜 dA, IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜),
    mul_zero, zero_add, add_zero, neg_mul, neg_add_cancel, Prod.mk_zero_zero]

private theorem oddExtensionDifferential_mul_eq_zero [IsStrictlyGradedComm 𝒜] (hd_odd : Odd d)
    (hf : f ∈ 𝒜 (d - 1)) {b : A}
    (hb : b ∈ oddPart 𝒜) : oddExtensionDifferential 𝒜 dA d f (inclusion 𝒜 d b * generator 𝒜 d) *
      (inclusion 𝒜 d b * generator 𝒜 d) = 0 := by
  refine (coefficients 𝒜 d).injective ?_
  simp [oddExtensionDifferential_coefficients, signRingHom_eq_of_odd 𝒜 hd_odd,
    signRingHom_eq_neg_oddPart 𝒜 hb, mul_assoc,
    evenPart_mul_comm 𝒜 (mem_evenPart_of_odd 𝒜 hd_odd hf), mul_self_eq_zero_of_mem_oddPart 𝒜 hb,
    ← mul_assoc b b]

/-- The differential of $A\langle T \rangle$ is compatible with divided powers. -/
theorem oddExtensionDifferential_compatible [IsStrictlyGradedComm 𝒜]
    [IsGradedDerivation 𝒜 dA] (γ : DividedPowerStructure 𝒜)
    [IsCompatibleWithDifferential γ dA] (hd : 0 < d) (hd_odd : Odd d) (hf : f ∈ 𝒜 (d - 1)) :
    IsCompatibleWithDifferential (oddVariableDividedPowerStructure 𝒜 γ d hd hd_odd)
      (oddExtensionDifferential 𝒜 dA d f) := by
  have := oddExtensionDifferential_isGradedDerivation 𝒜 dA hd hd_odd hf
  set δ := oddVariableDividedPowerStructure 𝒜 γ d hd hd_odd
  refine ⟨fun {n x} hn hx ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨ha, hb⟩ := (mem_positiveEvenPart_grade_iff hd_odd).1 hx
  obtain ⟨q, hq⟩ := id hd_odd
  have hT : generator 𝒜 d ∈ grade 𝒜 d (2 * q + 1) := hq ▸ generator_mem_grade 𝒜 d
  have hbT : inclusion 𝒜 d (coefficients 𝒜 d x).2 ∈ oddPart (grade 𝒜 d) :=
    ringHom_mem_oddPart 𝒜 _ _ (fun m _ ↦ inclusion_mem_grade 𝒜 d m) hb
  have hzero (n : ℕ) (hn : 1 < n) := δ.dpow_odd_mul_odd_eq_zero hn hbT hT
  have hpos := DividedPowerStructure.oddPart_mul_odd_mem_positiveEvenPart hbT hT
  rw [← inclusion_fst_add_inclusion_snd_mul_generator 𝒜 d x]
  refine IsGradedDerivation.map_dpow_add _ δ
    (ringHom_mem_positiveEvenPart 𝒜 _ _ (fun m _ ↦ inclusion_mem_grade 𝒜 d m) ha) hpos
    (fun n ↦ ?_) (fun n ↦ ?_) n
  · have h (n) := oddVariableDividedPowerStructure_isExtension 𝒜 γ d hd hd_odd n _ ha
    refine (congrArg _ (h _)).trans (Eq.trans ?_ (congrArg _ (h _)).symm)
    rw [oddExtensionDifferential_inclusion, oddExtensionDifferential_inclusion,
      IsCompatibleWithDifferential.d_dpow n.succ_ne_zero ha, map_mul, Nat.succ_sub_one]
  · match n with
    | 0 => rw [zero_add, δ.dpow_one hpos, δ.dpow_zero hpos, mul_one]
    | 1 =>
      rw [δ.dpow_one hpos]
      exact (congrArg _ (hzero 2 (by lia))).trans ((map_zero _).trans
        (oddExtensionDifferential_mul_eq_zero 𝒜 dA hd_odd hf hb).symm)
    | n + 2 =>
      refine (congrArg _ (hzero _ (by lia))).trans ((map_zero _).trans ?_)
      exact ((congrArg _ (hzero _ (by lia))).trans (mul_zero _)).symm

end DividedPowers.TateResolution
