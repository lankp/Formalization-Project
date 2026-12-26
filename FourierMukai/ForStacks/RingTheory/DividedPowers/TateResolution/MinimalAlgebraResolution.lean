/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Order.WellFounded.ExistsForall
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.DerivationExtension
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.IdealSubmodule
public import FourierMukai.Tags.Attribute

/-!
# Minimal algebra resolutions of the residue field

Let `P` be a local ring with maximal ideal `𝔪` and let $X=P\langle\dots,S_i,\dots\rangle$ be a
divided power polynomial algebra with a differential `d`, whose variables are ordered by an initial
segment of the natural numbers with increasing degrees.  Suppose that `X` is a resolution of $P/𝔪$,
that the boundaries of the variables of degree one minimally generate `𝔪`, and that the boundary
$dS_\alpha$ of a variable of larger degree is not a boundary in
$P\langle S_1,\dots,S_{\alpha-1}\rangle$.  Then $dX\subseteq\mathfrak mX$.

## Main results

* `…GradedDividedPowerPolynomial.exists_isGammaDerivation_dual`: the derivations $J^\alpha$ of `X`
  with $J^\alpha(S_\alpha)=1$ which vanish on $P\langle S_1,\dots,S_{\alpha-1}\rangle$.
* `…GradedDividedPowerPolynomial.coeff_mem_of_forall_map_mem`: modulo `𝔪`, the common kernel of the
  $J^\alpha$ consists of the coefficients.
* `…GradedDividedPowerPolynomial.d_mem_idealSubmodule_maximalIdeal`: $dX\subseteq\mathfrak mX$.

## Implementation notes

The indexing of the variables is a linear order on `G.Variable` with `LocallyFiniteOrderBot`, for
which the degree is monotone.  The algebra $X^\alpha=P\langle S_1,\dots,S_\alpha\rangle$ is the
stage `G.stage (Finset.Iic α)`, and $X^{\alpha-1}$ is `G.stage (Finset.Iio α)`.  The derivations
are those of `DerivationExtension`, with its signs.

## References

* [Gul68] T. H. Gulliksen, *A proof of the existence of minimal R-algebra resolutions*.

## Tags

minimal resolution, divided powers, Tate resolution, derivation
-/

@[expose] public section

universe u v w

open IsLocalRing

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} {G : GradedDividedPowerPolynomial 𝒜 γ ι}
  [LinearOrder G.Variable] {n : ℕ} {ϑ : A →ₗ[R] A}

/-- For a Γ-derivation `ϑ` with $\vartheta(S)=1$ and $\vartheta(x_i)=0$ for the variables below
`S`, the value at a normal monomial in the variables up to `S`: it is `0` if `S` does not occur, and
otherwise it is, up to the sign $(-1)^{nw}$ with `w` the weight of the part below `S`, the monomial
with the exponent of `S` lowered by one. -/
theorem IsGammaDerivation.map_monomial_of_le
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) {a : G.Variable}
    (h1 : ϑ (G.generator a) = 1) (h0 : ∀ i < a, ϑ (G.generator i) = 0) {ν : G.Variable →₀ ℕ}
    (hν : G.IsAdmissible ν) (hle : ∀ i ∈ ν.support, i ≤ a) :
    ϑ (G.monomial ν) = if ν a = 0 then 0 else
      (-1 : R) ^ (n * G.weight (ν.filter (· < a))) • G.monomial (ν - Finsupp.single a 1) := by
  classical
  have hsupp {i} (hi : i ∈ (ν.filter (· < a)).support) : i < a := by
    by_contra hia
    exact Finsupp.mem_support_iff.1 hi (Finsupp.filter_apply_neg _ _ hia)
  have h0' : ϑ (G.monomial (ν.filter (· < a))) = 0 :=
    h.map_eq_zero_of_mem_stage (V := (ν.filter (· < a)).support) (fun i hi ↦ h0 i (hsupp hi))
      (monomial_mem_stage subset_rfl)
  have hgt : ν.filter (a < ·) = 0 := (Finsupp.filter_eq_zero_iff _ _).2 fun i hi ↦
    Finsupp.notMem_support_iff.1 fun h ↦ (hle i h).not_gt hi
  have hdec := G.monomial_eq_filter_mul ν a
  rw [hgt, monomial_zero, mul_one] at hdec
  split_ifs with ha
  · rw [hdec, ha, variablePower_zero, mul_one, h0']
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [hdec, hk, h.map_mul_variablePower_succ _ k (fun ho ↦ hk.symm.trans_le (hν a ho)), h0',
      zero_mul, zero_add, h1, one_mul, signRingHom_of_mem 𝒜 n _ (monomial_mem_grade (hν.filter _)),
      smul_mul_assoc]
    congr 1
    have := G.monomial_mul_variablePower_mul_monomial (j := a) (β := ν.filter (· < a)) (δ := 0)
      (fun i hi ↦ hsupp hi) (by simp) k
    rw [monomial_zero, mul_one, add_zero] at this
    rw [this]
    congr 1
    have hd := ν.filter_lt_add_single_add_filter_gt a
    rw [hgt, add_zero, hk] at hd
    conv_rhs => rw [← hd, Nat.succ_eq_add_one, Finsupp.single_add, ← add_assoc,
      add_tsub_cancel_right]

/-- **The exact sequence (6) modulo `I`**: let `ϑ` be a Γ-derivation with $\vartheta(S)=1$ and
$\vartheta(x_i)=0$ for the variables below `S`, and `x` an element, given by its normal form, in
variables up to `S`.  If $\vartheta(x)\in IP\langle X\rangle$, then the coefficients of the normal
monomials of `x` in which `S` occurs lie in `I`. -/
theorem IsGammaDerivation.coeff_mem_of_map_mem
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) {a : G.Variable}
    (h1 : ϑ (G.generator a) = 1) (h0 : ∀ i < a, ϑ (G.generator i) = 0) {I : Ideal P}
    {c : (G.Variable →₀ ℕ) →₀ P} (hc : ∀ ν ∈ c.support, G.IsAdmissible ν)
    (hle : ∀ ν ∈ c.support, ∀ i ∈ ν.support, i ≤ a)
    (hϑ : ϑ (G.monomialSumMap c) ∈ idealSubmodule ι I) {ν : G.Variable →₀ ℕ} (hν : ν a ≠ 0) :
    c ν ∈ I := by
  classical
  by_cases hνc : ν ∈ c.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hνc]
    exact zero_mem _
  have hadm {μ : G.Variable →₀ ℕ} (hμ : μ ∈ c.support) :
      G.IsAdmissible (μ - Finsupp.single a 1) := fun i hi ↦
    (Nat.sub_le _ _).trans (hc μ hμ i hi)
  have key := standardCoeffs_mem_of_mem_idealSubmodule hϑ (ν - Finsupp.single a 1)
  rw [monomialSumMap_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ν] at key
  · rw [h.map_mul_coefficient, standardCoeffs_mul_coefficient,
      h.map_monomial_of_le h1 h0 (hc ν hνc) (hle ν hνc), ite_eq_right hν, map_smul,
      ← mul_one (G.monomial _), ← map_one ι, standardCoeffs_monomial_mul (hadm hνc),
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_mul_assoc, one_mul] at key
    rcases neg_one_pow_eq_or R (n * G.weight (ν.filter (· < a))) with hs | hs
    · rwa [hs, one_smul] at key
    · rwa [hs, neg_smul, one_smul, neg_mem_iff] at key
  · intro μ hμ hne
    rw [h.map_mul_coefficient, standardCoeffs_mul_coefficient,
      h.map_monomial_of_le h1 h0 (hc μ hμ) (hle μ hμ)]
    split_ifs with hμa
    · simp
    · rw [map_smul, ← mul_one (G.monomial _), ← map_one ι, standardCoeffs_monomial_mul (hadm hμ),
        Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, zero_mul]
      intro he
      exact hne (by rw [← Finsupp.sub_add_single_one_cancel hμa,
        ← Finsupp.sub_add_single_one_cancel hν, he])
  · exact fun h ↦ absurd hνc h

/-- If the coefficients of the monomials in which `a` occurs lie in `I` and
$\vartheta(x)\in IP\langle X\rangle$, then $\vartheta(x')\in IP\langle X\rangle$ for the part $x'$
of `x` on the other monomials. -/
private theorem IsGammaDerivation.map_monomialSumMap_filter_mem
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) {a : G.Variable} {I : Ideal P}
    {c : (G.Variable →₀ ℕ) →₀ P} (hac : ∀ ν : G.Variable →₀ ℕ, ν a ≠ 0 → c ν ∈ I)
    (hϑ : ϑ (G.monomialSumMap c) ∈ idealSubmodule ι I) :
    ϑ (G.monomialSumMap (c.filter fun ν ↦ ν a = 0)) ∈ idealSubmodule ι I := by
  classical
  have hmem : G.monomialSumMap (c.filter fun ν ↦ ¬ν a = 0) ∈ idealSubmodule ι I := by
    rw [monomialSumMap_apply]
    refine Submodule.sum_mem _ fun μ hμ ↦ G.mul_coefficient_mem_idealSubmodule ?_ _
    rw [Finsupp.support_filter, Finset.mem_filter] at hμ
    exact (Finsupp.filter_apply_pos (fun ν : G.Variable →₀ ℕ ↦ ¬ν a = 0) c hμ.2).symm ▸ hac _ hμ.2
  have hsum : G.monomialSumMap (c.filter fun ν ↦ ν a = 0) =
      G.monomialSumMap c - G.monomialSumMap (c.filter fun ν ↦ ¬ν a = 0) := by
    rw [eq_sub_iff_add_eq, ← map_add]
    exact congrArg _ (Finsupp.filter_add_filter_not c fun ν : G.Variable →₀ ℕ ↦ ν a = 0)
  rw [hsum, map_sub]
  exact sub_mem hϑ (h.map_mem_idealSubmodule hmem)

/-- **Inclusion (8)**: let $J^\gamma$ be Γ-derivations with $J^\gamma(x_\gamma)=1$ and
$J^\gamma(x_i)=0$ for $i<\gamma$.  If $J^\gamma(x)\in IP\langle X\rangle$ for all `γ`, then all
coefficients of `x`, except that of the monomial `1`, lie in `I`. -/
theorem coeff_mem_of_forall_map_mem {J : G.Variable → A →ₗ[R] A} {m : G.Variable → ℕ}
    (hJ : ∀ a, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(m a : ℤ)) (J a))
    (h1 : ∀ a, J a (G.generator a) = 1) (h0 : ∀ a, ∀ i < a, J a (G.generator i) = 0) {I : Ideal P}
    {c : (G.Variable →₀ ℕ) →₀ P} (hc : ∀ ν ∈ c.support, G.IsAdmissible ν)
    (hJc : ∀ a, J a (G.monomialSumMap c) ∈ idealSubmodule ι I) {ν : G.Variable →₀ ℕ}
    (hν : ν ≠ 0) : c ν ∈ I := by
  classical
  suffices H : ∀ (V : Finset G.Variable) (c : (G.Variable →₀ ℕ) →₀ P),
      (∀ ν ∈ c.support, G.IsAdmissible ν) → (∀ ν ∈ c.support, ν.support ⊆ V) →
      (∀ a, J a (G.monomialSumMap c) ∈ idealSubmodule ι I) → ∀ ν ≠ 0, c ν ∈ I from
    H (c.support.biUnion Finsupp.support) c hc
      (fun ν hν ↦ Finset.subset_biUnion_of_mem Finsupp.support hν) hJc ν hν
  intro V
  induction V using Finset.induction_on_max with
  | empty =>
    intro c _ hV _ ν hν
    rw [Finsupp.notMem_support_iff.1 fun h ↦ hν
      (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 (hV ν h)))]
    exact zero_mem _
  | insert a V ha ih =>
    intro c hc hV hJc ν hν
    have hac {ν : G.Variable →₀ ℕ} (hν : ν a ≠ 0) : c ν ∈ I :=
      (hJ a).coeff_mem_of_map_mem (h1 a) (h0 a) hc (fun ν hν i hi ↦ by
        rcases Finset.mem_insert.1 (hV ν hν hi) with rfl | hi
        exacts [le_rfl, (ha i hi).le]) (hJc a) hν
    by_cases hνa : ν a = 0
    swap
    · exact hac hνa
    have hf {μ} (hμ : μ ∈ (c.filter fun ν ↦ ν a = 0).support) : μ ∈ c.support ∧ μ a = 0 := by
      rwa [Finsupp.support_filter, Finset.mem_filter] at hμ
    have := ih (c.filter fun ν ↦ ν a = 0) (fun μ hμ ↦ hc μ (hf hμ).1)
      (fun μ hμ i hi ↦ (Finset.mem_insert.1 (hV μ (hf hμ).1 hi)).resolve_left fun h ↦
        Finsupp.mem_support_iff.1 hi (h ▸ (hf hμ).2))
      (fun b ↦ (hJ b).map_monomialSumMap_filter_mem (fun _ ↦ hac) (hJc b)) ν hν
    exact Finsupp.filter_apply_pos (fun ν : G.Variable →₀ ℕ ↦ ν a = 0) c hνa ▸ this

/-- The sign $(-1)^n$ is its own inverse. -/
theorem gradedSign_mul_self (R : Type u) [CommRing R] (n : ℤ) :
    DifferentialGraded.gradedSign R n * DifferentialGraded.gradedSign R n = 1 := by
  rw [DifferentialGraded.gradedSign, ← mul_pow]
  simp

section Differential

variable (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]

omit [IsStrictlyGradedComm 𝒜] in
private theorem d_mem_of_forall_mem_grade {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d]
    {S : Submodule R A} (H : ∀ (r : ℕ) (x : A), d x ∈ 𝒜 r → d x ∈ S) (x : A) : d x ∈ S := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | @homogeneous m x =>
    cases m with
    | zero => rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) x.2]; exact zero_mem _
    | succ m => exact H m _ (IsDifferentialGradedAlgebra.d_mem x.2)

omit [IsCompatibleWithDifferential γ d] in
/-- **Inclusion (9)** of [Gul68]: if there are Γ-derivations $J^\gamma$ of degree $-|x_\gamma|$
which commute with `d` up to the sign, with $J^\gamma(x_\gamma)=1$ and $J^\gamma(x_i)=0$ for
$i<\gamma$, then $d(P\langle X\rangle)\subseteq JP\langle X\rangle$, for `J` the ideal of the
coefficients which are boundaries. -/
theorem d_mem_idealSubmodule_of_dual {J : G.Variable → A →ₗ[R] A}
    (hJ : ∀ a, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree a : ℤ)) (J a))
    (h1 : ∀ a, J a (G.generator a) = 1) (h0 : ∀ a, ∀ i < a, J a (G.generator i) = 0)
    (hd : ∀ a x, d (J a x) = DifferentialGraded.gradedSign R (G.varDegree a) • J a (d x))
    (x : A) : d x ∈ idealSubmodule ι (G.boundaryIdeal d) := by
  refine d_mem_of_forall_mem_grade (𝒜 := 𝒜) (d := d) (fun r ↦ ?_) x
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h := G.coefficientProj_d_mem_boundaryIdeal d x
      rw [← G.coefficient_coefficientProj_of_mem hx, ← one_mul (ι _)]
      exact G.mul_coefficient_mem_idealSubmodule h 1
    · obtain ⟨c, hc, hcx⟩ := G.exists_monomialSumMap_eq_of_mem hx
      rw [← hcx, monomialSumMap_apply]
      refine Submodule.sum_mem _ fun ν hν ↦ G.mul_coefficient_mem_idealSubmodule
        (coeff_mem_of_forall_map_mem hJ h1 h0 (fun ν hν ↦ (hc ν hν).1) (fun a ↦ ?_) ?_) _
      · have hs : J a (d x) = d (DifferentialGraded.gradedSign R (G.varDegree a) • J a x) := by
          rw [map_smul, hd, smul_smul, gradedSign_mul_self, one_smul]
        have hm := (hJ a).map_mem hx
        rw [hcx]
        rcases lt_or_ge r (G.varDegree a) with hlt | hge
        · rw [eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) hm]
          exact zero_mem _
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
          rw [show -((G.varDegree a + m : ℕ) : ℤ) - -(G.varDegree a : ℤ) = -(m : ℤ) by
            push_cast; ring, cohomologicalGrade_neg_natCast, hs] at hm
          rw [hs]
          exact ih m (by have := G.varDegree_pos a; lia) _ hm
      · rintro rfl
        have := (hc 0 hν).2
        simp [weight] at this
        lia

variable {d}

/-- A homogeneous element of degree less than $|S_\alpha|$ lies in
$P\langle S_i:i<\alpha\rangle$. -/
theorem mem_stage_Iio_of_mem [LocallyFiniteOrderBot G.Variable] (hord : Monotone G.varDegree)
    {a : G.Variable} {m : ℕ} {x : A} (hx : x ∈ 𝒜 m) (hm : m < G.varDegree a) :
    x ∈ G.stage (Finset.Iio a) :=
  G.mem_stage_of_mem hx fun _ hi ↦ Finset.mem_Iio.2 (hord.reflect_lt (hi.trans_lt hm))

omit [IsCompatibleWithDifferential γ d] in
/-- The boundary $dS_\alpha$ lies in $P\langle S_i:i<\alpha\rangle$. -/
theorem d_generator_mem_stage_Iio [LocallyFiniteOrderBot G.Variable] (hord : Monotone G.varDegree)
    (a : G.Variable) : d (G.generator a) ∈ G.stage (Finset.Iio a) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (G.varDegree_pos a).ne'
  have ha := G.generator_mem_grade a
  rw [hm] at ha
  exact mem_stage_Iio_of_mem hord (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) ha)
    (hm.symm ▸ m.lt_succ_self)

omit [IsCompatibleWithDifferential γ d] in
/-- For variables ordered by degree, let `x_i` and `x_h` be different variables of the same degree
larger than one and `p` a coefficient, which lies in the ideal of the boundaries of degree zero if
$h>i$.  Then $p\,dx_h$ is the boundary of an element of $P\langle x_k:k<i\rangle$. -/
theorem exists_d_eq_coefficient_mul_d_generator [LocallyFiniteOrderBot G.Variable]
    (hord : Monotone G.varDegree) {i h : G.Variable} (hi : 1 < G.varDegree i) (hne : h ≠ i)
    (hdeg : G.varDegree h = G.varDegree i) {p : P} (hp : i < h → p ∈ G.boundaryIdeal d) :
    ∃ e ∈ G.stage (Finset.Iio i), d e = ι p * d (G.generator h) := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact ⟨ι p * G.generator h, mul_mem (G.coeff_mem_stage _ _) (by
      simpa using G.variablePower_mem_stage (Finset.mem_Iio.2 hlt) 1), G.d_coefficient_mul d _ _⟩
  · obtain ⟨t, ht, hdt⟩ := mem_boundaryIdeal.1 (hp hgt)
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (G.varDegree_pos h).ne'
    have hsh : d (G.generator h) ∈ 𝒜 l := IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (by
      have := G.generator_mem_grade h
      rwa [hl] at this)
    refine ⟨t * d (G.generator h), mul_mem (mem_stage_Iio_of_mem hord ht hi)
      (mem_stage_Iio_of_mem hord hsh (by lia)), ?_⟩
    rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) ht hsh, hdt,
      IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜), mul_zero, smul_zero, add_zero]

omit [IsCompatibleWithDifferential γ d] in
/-- **Conditions (v) of [Gul68] exclude a relation** $dx_i=u\bigl(\sum_hc_h\,dx_h+dw\bigr)$ with
finitely many variables $x_h\ne x_i$ of the degree of `x_i`, an element `w` of that degree in
variables of smaller degree and $c_h\in\mathfrak m$ for $h>i$. -/
theorem d_generator_ne_coefficient_mul_sum_add [IsLocalRing P] [LocallyFiniteOrderBot G.Variable]
    (hord : Monotone G.varDegree) (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    {i : G.Variable} {S V : Finset G.Variable} (hS : ∀ h ∈ S, h ≠ i ∧ G.varDegree h = G.varDegree i)
    {c : G.Variable → P} (hc : ∀ h ∈ S, i < h → c h ∈ maximalIdeal P)
    (hV : ∀ k ∈ V, G.varDegree k < G.varDegree i) {w : A} (hw : w ∈ G.stage V) (u : P) :
    d (G.generator i) ≠ ι u * (∑ h ∈ S, ι (c h) * d (G.generator h) + d w) := by
  classical
  intro hrel
  rcases (Nat.one_le_iff_ne_zero.2 (G.varDegree_pos i).ne').eq_or_lt with h1 | h1
  · have hw0 : d w = 0 := by
      obtain rfl : V = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ by
        have := hV k hk
        have := G.varDegree_pos k
        lia
      obtain ⟨p, rfl⟩ := G.mem_stage_empty_iff.1 hw
      exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (G.coefficient_mem p)
    have hq {h : G.Variable} (hh : h ∈ S) :
        ι (G.coefficientProj (d (G.generator h))) = d (G.generator h) :=
      G.coefficient_coefficientProj_of_mem (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (by
        have := G.generator_mem_grade h
        rwa [(hS h hh).2, ← h1] at this))
    refine hv₁ i h1.symm (u * ∑ h ∈ S, c h * G.coefficientProj (d (G.generator h)))
      (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun h hh ↦ Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨h, (hS h hh).1, (hS h hh).2.trans h1.symm, hq hh⟩))) ?_
    rw [hrel, hw0, add_zero, map_mul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun h hh ↦ by rw [map_mul, hq hh])
  · have he (h : S) := exists_d_eq_coefficient_mul_d_generator (d := d) hord h1 (hS h h.2).1
      (hS h h.2).2 fun hi ↦ hJ.symm ▸ hc h h.2 hi
    choose e heV hde using he
    refine hv₂ i h1 (ι u * (∑ h, e h + w)) (mul_mem (G.coeff_mem_stage _ _)
      (add_mem (sum_mem fun h _ ↦ heV h) (G.stage_mono (fun k hk ↦
        Finset.mem_Iio.2 (hord.reflect_lt (hV k hk))) hw))) ?_
    rw [hrel, G.d_coefficient_mul d, map_add, map_sum, ← Finset.sum_coe_sort S]
    exact congrArg (fun a ↦ ι u * (a + d w)) (Finset.sum_congr rfl fun h _ ↦ hde h)

omit [IsCompatibleWithDifferential γ d] in
/-- The coefficients $r_i$ of the variables of degree `m` in a cycle
$z=x+\sum_ir_iS_i$ of degree `m`, where `x` is an element in variables of smaller degree, lie in
`𝔪`, by conditions (v) of [Gul68]: "Differentiation yields $\sum r_is_i\in B(X^{\mu-1})$.  It
follows from (v) that $r_i\in\mathfrak m$". -/
theorem variableCoeffs_mem_maximalIdeal_of_d_eq_zero [IsLocalRing P]
    [LocallyFiniteOrderBot G.Variable] (hord : Monotone G.varDegree)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    {m : ℕ} {z : A} (hz : z ∈ 𝒜 m) (hdz : d z = 0) (i : G.Variable) :
    G.variableCoeffs z i ∈ maximalIdeal P := by
  classical
  set c := G.variableCoeffs z
  by_contra hi
  obtain ⟨i, hiT, hmax⟩ := (c.support.filter fun i ↦ c i ∉ maximalIdeal P).exists_max_image id
    ⟨i, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h ↦ hi (h ▸ zero_mem _), hi⟩⟩
  obtain ⟨his, hi⟩ := Finset.mem_filter.1 hiT
  have hdeg {h : G.Variable} (hh : h ∈ c.support) : G.varDegree h = m :=
    G.varDegree_eq_of_variableCoeffs_ne_zero hz (Finsupp.mem_support_iff.1 hh)
  obtain ⟨u, hu⟩ : IsUnit (c i) := by simpa using hi
  obtain ⟨w, hw, ⟨V, hV, hwV⟩, hzw⟩ := G.exists_eq_sum_variableCoeffs_add hz
  refine d_generator_ne_coefficient_mul_sum_add hord hJ hv₁ hv₂ (i := i) (S := c.support.erase i)
    (V := V) (c := c) (fun h hh ↦ ?_) (fun h hh hih ↦ ?_) (fun k hk ↦ (hV k hk).trans_eq
      (hdeg his).symm) hwV (-(↑u⁻¹ : P)) ?_
  · obtain ⟨hne, hhs⟩ := Finset.mem_erase.1 hh
    exact ⟨hne, (hdeg hhs).trans (hdeg his).symm⟩
  · by_contra hcm
    exact (hmax h (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hh, hcm⟩)).not_gt hih
  · have h := hdz
    rw [hzw, map_add, Finsupp.sum, map_sum, ← Finset.add_sum_erase _ _ his] at h
    simp only [G.d_coefficient_mul d] at h
    rw [add_assoc] at h
    rw [← neg_eq_of_add_eq_zero_right h, map_neg, neg_mul_neg, ← mul_assoc, ← map_mul, ← hu,
      Units.inv_mul, map_one, one_mul]

omit [IsCompatibleWithDifferential γ d] in
/-- Let `ϑ` be a Γ-derivation of degree $-|x_a|$ which vanishes at the variables below $x_a$.  If
$|\partial x_b|=|x_a|$, then $\vartheta(\partial x_b)$ is the boundary of an element of degree
one. -/
private theorem exists_mem_grade_one_d_eq_apply [IsLocalRing P]
    [LocallyFiniteOrderBot G.Variable] (hord : Monotone G.varDegree)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    {a b : G.Variable}
    (hϑ : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree a : ℤ)) ϑ)
    (h0 : ∀ i < a, ϑ (G.generator i) = 0) (hs : d (G.generator b) ∈ 𝒜 (G.varDegree a)) :
    ∃ g ∈ 𝒜 1, d g = ϑ (d (G.generator b)) := by
  obtain ⟨w, hw, ⟨V, hV, hwV⟩, hzw⟩ := G.exists_eq_sum_variableCoeffs_add hs
  have hϑw : ϑ w = 0 := hϑ.map_eq_zero_of_mem_stage
    (fun i hi ↦ h0 i (hord.reflect_lt (hV i hi))) hwV
  have hds : d (d (G.generator b)) = 0 := IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) _
  have hq : ∃ q ∈ maximalIdeal P, ι q = ϑ (d (G.generator b)) := by
    refine ⟨∑ i ∈ (G.variableCoeffs (d (G.generator b))).support,
      G.variableCoeffs (d (G.generator b)) i * G.coefficientProj (ϑ (G.generator i)),
      Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _
        (variableCoeffs_mem_maximalIdeal_of_d_eq_zero hord hJ hv₁ hv₂ hs hds i), ?_⟩
    conv_rhs => rw [hzw]
    rw [map_add, hϑw, add_zero, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : ϑ (G.generator i) ∈ 𝒜 0 := by
      have := hϑ.map_mem (G.generator_mem_grade i)
      rwa [G.varDegree_eq_of_variableCoeffs_ne_zero hs (Finsupp.mem_support_iff.1 hi),
        sub_self, cohomologicalGrade_zero] at this
    rw [G.coefficient_mul_comm, hϑ.map_mul_coefficient, map_mul,
      G.coefficient_coefficientProj_of_mem hi0, G.coefficient_mul_comm]
  obtain ⟨q, hq, hqe⟩ := hq
  obtain ⟨g, hg, hdg⟩ := mem_boundaryIdeal.1 (hJ ▸ hq)
  exact ⟨g, hg, hdg.trans hqe⟩

omit [IsCompatibleWithDifferential γ d] in
/-- **Step (4)** of [Gul68].  Let $P\langle X\rangle$ be a resolution of the residue field of the
local ring `P`, with variables ordered by degree, such that the boundary of no variable of degree
one lies in the ideal generated by those of the others (`hv₁`), and the boundary of no variable of
larger degree is the boundary of an element in the variables before it (`hv₂`).  Let `j` be a
derivation of $X^\gamma$ of degree $-|S_\alpha|$ which vanishes at the variables below $S_\alpha$,
with $\alpha\le\gamma$.  Then $j(s_{\gamma+1})$ is a boundary in $X^\gamma$. -/
theorem exists_d_eq_apply_d_generator [IsLocalRing P]
    [LocallyFiniteOrderBot G.Variable] (hord : Monotone G.varDegree)
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    {a b : G.Variable} (hab : a < b)
    (h : G.IsStageDerivation d (Finset.Iio b) (G.varDegree a) ϑ)
    (h0 : ∀ i < a, ϑ (G.generator i) = 0) :
    ∃ g ∈ G.stage (Finset.Iio b), g ∈ cohomologicalGrade 𝒜 (-(G.varDegree b : ℤ) + G.varDegree a) ∧
      d g = DifferentialGraded.gradedSign R (G.varDegree a) • ϑ (d (G.generator b)) := by
  classical
  set n := G.varDegree a
  have hn : 0 < n := G.varDegree_pos a
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (G.varDegree_pos b).ne'
  have hnb : n ≤ m + 1 := (hord hab.le).trans_eq hm
  have hs : d (G.generator b) ∈ 𝒜 m := IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (by
    have hb := G.generator_mem_grade b
    rwa [hm] at hb)
  have hsV := d_generator_mem_stage_Iio (d := d) hord b
  have hds : d (d (G.generator b)) = 0 := IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) _
  have hmem := h.isGammaDerivation.map_mem hs
  rcases lt_or_ge m n with hlt | hge
  · exact ⟨0, zero_mem _, zero_mem _, by
      rw [map_zero, eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) hmem, smul_zero]⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [show -((n + p : ℕ) : ℤ) - -(n : ℤ) = -(p : ℤ) by push_cast; ring,
    cohomologicalGrade_neg_natCast] at hmem
  have hdeg {g : A} (hg : g ∈ 𝒜 (p + 1)) :
      g ∈ cohomologicalGrade 𝒜 (-(G.varDegree b : ℤ) + n) := by
    rwa [show -(G.varDegree b : ℤ) + n = -((p + 1 : ℕ) : ℤ) by rw [hm]; push_cast; ring,
      cohomologicalGrade_neg_natCast]
  obtain ⟨g, hg, hdg⟩ : ∃ g ∈ 𝒜 (p + 1), d g = ϑ (d (G.generator b)) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact exists_mem_grade_one_d_eq_apply hord hJ hv₁ hv₂ h.isGammaDerivation h0 hs
    · exact hexact p _ hp hmem (by rw [h.d_apply hsV, hds, map_zero, smul_zero])
  exact ⟨DifferentialGraded.gradedSign R n • g,
    G.smul_mem_stage _ _ (mem_stage_Iio_of_mem hord hg (by lia)),
    Submodule.smul_mem _ _ (hdeg hg), by rw [map_smul, hdg]⟩

/-- **The derivations $j^{\alpha,\beta}$ of $X^\beta$.**  For variables $S_\alpha$, $S_\beta$ and a
family `g` of derivations, indexed by the variables below $S_\beta$: `ϑ` is a derivation of the
differential graded algebra $X^\beta$, of degree $-|S_\alpha|$, which extends the derivations $g_c$
of $X^c$ for $c<\beta$; it is zero if $\beta<\alpha$ and has the value `1` at $S_\alpha$ if
$\beta=\alpha$. -/
structure IsDualDerivation [LocallyFiniteOrderBot G.Variable] (d : A →ₗ[R] A) (a : G.Variable)
    (g : G.Variable → A →ₗ[R] A) (b : G.Variable) (ϑ : A →ₗ[R] A) : Prop where
  /-- `ϑ` is a derivation of $X^\beta$ of degree $-|S_\alpha|$. -/
  isStageDerivation : G.IsStageDerivation d (Finset.Iic b) (G.varDegree a) ϑ
  /-- `ϑ` extends the derivations of the family. -/
  apply_eq : ∀ c < b, ∀ x ∈ G.stage (Finset.Iic c), ϑ x = g c x
  /-- `ϑ` is zero if $\beta<\alpha$. -/
  eq_zero : b < a → ϑ = 0
  /-- The value of `ϑ` at $S_\alpha$ is `1` if $\beta=\alpha$. -/
  apply_generator : b = a → ϑ (G.generator a) = 1

section Dual

variable [LocallyFiniteOrderBot G.Variable] {a b : G.Variable} {g : G.Variable → A →ₗ[R] A}

omit [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d] in
/-- The algebra $X^c$ is contained in $P\langle S_i:i<\beta\rangle$ for $c<\beta$. -/
theorem stage_Iic_le_stage_Iio {c : G.Variable} (hc : c < b) :
    G.stage (Finset.Iic c) ≤ G.stage (Finset.Iio b) :=
  G.stage_mono fun _ hi ↦ Finset.mem_Iio.2 ((Finset.mem_Iic.1 hi).trans_lt hc)

/-- For variables ordered by degree, given the dual derivations at the stages below $S_\alpha$,
there is one at the stage of $S_\alpha$: it vanishes at the variables below $S_\alpha$ and has the
value `1` at $S_\alpha$.  In [Gul68]: "Let $j=0$ be the trivial derivation on $X^{\alpha-1}$.  Put
$G=1$ and let $j^\alpha$ be the extension of $j$ given by (2) resp. (3)". -/
theorem exists_isDualDerivation_self (hord : Monotone G.varDegree)
    (hg : ∀ c < a, G.IsDualDerivation d a g c (g c)) : ∃ ϑ, G.IsDualDerivation d a g a ϑ := by
  obtain ⟨ϑ, hϑ, hext, h1⟩ := (IsStageDerivation.zero (d := d) G (Finset.Iio a)
    (G.varDegree a)).exists_insert (a := a) (by simp)
    (fun i hi ↦ G.stage_mono (Finset.Iio_subset_Iio (Finset.mem_Iio.1 hi).le)
      (d_generator_mem_stage_Iio hord i)) (d_generator_mem_stage_Iio hord a)
    (g := 1) (one_mem _) (by
      rw [neg_add_cancel, cohomologicalGrade_zero]
      exact SetLike.one_mem_graded 𝒜) (by
      rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (SetLike.one_mem_graded 𝒜)]
      simp)
  rw [Finset.Iio_insert] at hϑ
  exact ⟨ϑ, hϑ, fun c hc x hx ↦ by
    rw [hext x (stage_Iic_le_stage_Iio hc hx), (hg c hc).eq_zero hc],
    fun h ↦ absurd h (lt_irrefl _), fun _ ↦ h1⟩

/-- Let $P\langle X\rangle$ be a resolution of the residue field of the local ring `P`, with
variables ordered by degree, such that the boundary of no variable of degree one lies in the ideal
generated by those of the others (`hv₁`), and the boundary of no variable of larger degree is the
boundary of an element in the variables before it (`hv₂`).  Let $\alpha<\beta$.  Dual derivations at
all stages below $S_\beta$ extend to one at the stage of $S_\beta$.  In [Gul68]: "If
$\alpha\le\gamma$ and $j^{\alpha,\gamma}$ is a derivation on $X^\gamma$ which is an extension of
$j^\alpha$, then $j^{\alpha,\gamma}$ can be extended to a derivation $j^{\alpha,\gamma+1}$ on
$X^{\gamma+1}$"; here $\beta=\gamma+1$. -/
theorem exists_isDualDerivation_of_lt [IsLocalRing P] (hord : Monotone G.varDegree)
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    (hab : a < b) (hg : ∀ c < b, G.IsDualDerivation d a g c (g c)) :
    ∃ ϑ, G.IsDualDerivation d a g b ϑ := by
  classical
  have hne : (Finset.Iio b).Nonempty := ⟨a, Finset.mem_Iio.2 hab⟩
  set p := (Finset.Iio b).max' hne
  have hpb : p < b := Finset.mem_Iio.1 (Finset.max'_mem _ hne)
  have hIio : Finset.Iio b = Finset.Iic p := Finset.Subset.antisymm
    (fun i hi ↦ Finset.mem_Iic.2 (Finset.le_max' _ _ hi))
    fun i hi ↦ Finset.mem_Iio.2 ((Finset.mem_Iic.1 hi).trans_lt hpb)
  have hgp {c} (hc : c < b) : ∀ x ∈ G.stage (Finset.Iic c), g p x = g c x := fun x hx ↦ by
    rcases (Finset.le_max' (Finset.Iio b) c (Finset.mem_Iio.2 hc)).eq_or_lt with heq | hcp
    · exact congrArg (g · x) heq.symm
    · exact (hg p hpb).apply_eq c hcp x hx
  have hp : G.IsStageDerivation d (Finset.Iio b) (G.varDegree a) (g p) :=
    hIio ▸ (hg p hpb).isStageDerivation
  obtain ⟨y, hy, hyn, hdy⟩ := exists_d_eq_apply_d_generator hord hexact hJ hv₁ hv₂ hab hp
    fun i hi ↦ by
      rw [hgp (hi.trans hab) _ (generator_mem_stage (Finset.mem_Iic.2 le_rfl)),
        (hg i (hi.trans hab)).eq_zero hi, LinearMap.zero_apply]
  obtain ⟨ϑ, hϑ, hext, -⟩ := hp.exists_insert (a := b) (by simp)
    (fun i hi ↦ G.stage_mono (Finset.Iio_subset_Iio (Finset.mem_Iio.1 hi).le)
      (d_generator_mem_stage_Iio hord i))
    (d_generator_mem_stage_Iio hord b) (G.stage_mono (Finset.subset_insert _ _) hy) hyn hdy
  rw [Finset.Iio_insert] at hϑ
  exact ⟨ϑ, hϑ, fun c hc x hx ↦ by rw [hext x (stage_Iic_le_stage_Iio hc hx), hgp hc x hx],
    fun h ↦ absurd h hab.not_gt, fun h ↦ absurd h hab.ne'⟩

/-- "For all $\alpha\ge1$, $j^\alpha$ can be extended to a derivation $J^\alpha$ on $X$ which is of
negative degree": there is a derivation $J^\alpha$ of the differential graded algebra `X`, of degree
$-|S_\alpha|$, with $J^\alpha(S_\alpha)=1$ and $J^\alpha(S_i)=0$ for $i<\alpha$. -/
theorem exists_isGammaDerivation_dual [IsLocalRing P] (hord : Monotone G.varDegree)
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    (a : G.Variable) :
    ∃ J : A →ₗ[R] A, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree a : ℤ)) J ∧
      (∀ x, d (J x) = DifferentialGraded.gradedSign R (G.varDegree a) • J (d x)) ∧
      J (G.generator a) = 1 ∧ ∀ i < a, J (G.generator i) = 0 := by
  have hwf : WellFounded ((· < ·) : G.Variable → G.Variable → Prop) := wellFounded_lt
  obtain ⟨j, hj⟩ := hwf.exists_forall_of_forall_exists (X := fun _ ↦ A →ₗ[R] A)
    (G.IsDualDerivation d a) (fun g g' b hg ϑ h ↦ { h with
      apply_eq := fun c hc x hx ↦ hg c hc ▸ h.apply_eq c hc x hx }) fun g b hg ↦ by
      rcases lt_trichotomy b a with hba | rfl | hab
      · exact ⟨0, .zero G _ _, fun c hc x _ ↦ by rw [(hg c hc).eq_zero (hc.trans hba)],
          fun _ ↦ rfl, fun h ↦ absurd h hba.ne⟩
      · exact exists_isDualDerivation_self hord hg
      · exact exists_isDualDerivation_of_lt hord hexact hJ hv₁ hv₂ hab hg
  obtain ⟨J, ⟨hJ', hJg⟩, -⟩ := G.existsUnique_isGammaDerivation (M := A) (cohomologicalGrade 𝒜)
    (fun p i v b hv hb ↦ by
      rw [op_smul_eq_mul, sub_eq_add_neg]
      exact SetLike.mul_mem_graded hv (by rwa [cohomologicalGrade_neg_natCast]))
    (-(G.varDegree a : ℤ)) (fun i ↦ j i (G.generator i))
    fun i ↦ (hj i).isStageDerivation.isGammaDerivation.map_mem (G.generator_mem_grade i)
  have hgen (i : G.Variable) : G.generator i ∈ G.stage (Finset.Iic i) :=
    generator_mem_stage (Finset.mem_Iic.2 le_rfl)
  have hJj (b : G.Variable) {x : A} (hx : x ∈ G.stage (Finset.Iic b)) : J x = j b x :=
    hJ'.eqOn_stage (hj b).isStageDerivation.isGammaDerivation (fun i hi ↦ by
      rw [hJg i]
      rcases (Finset.mem_Iic.1 hi).eq_or_lt with rfl | hib
      · rfl
      · exact ((hj b).apply_eq i hib _ (hgen i)).symm) hx
  refine ⟨J, hJ', fun x ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · obtain ⟨V, hV⟩ := G.finite_support x
    refine hJ'.d_apply_of_mem_stage (fun i _ ↦ ?_) hV
    rw [hJj i (hgen i), (hj i).isStageDerivation.d_apply (hgen i),
      hJj i (G.stage_mono Finset.Iio_subset_Iic_self (d_generator_mem_stage_Iio hord i))]
  · rw [hJg, (hj a).apply_generator rfl]
  · rw [hJg, (hj i).eq_zero hi, LinearMap.zero_apply]

end Dual

/-- **Theorem** ([Gul68]). A divided power polynomial algebra $X=P\langle\dots,S_i,\dots\rangle$
over a local ring which satisfies conditions (ii)–(v) is a minimal resolution of the residue field.

Source statement: "Let $R$ be a local Noetherian ring with maximal ideal $\mathfrak m$. There exists
an $R$-algebra $X$ which is an $R$-free resolution of $R/\mathfrak m$ with the property (i)
$dX\subset\mathfrak mX$ $d$ being the differential on $X$. In fact every $R$-algebra satisfying
(ii)–(v) below has the property (i). (ii) $H_p(X)=0$ for $p\ne0$. $H_0(X)=R/\mathfrak m$. (iii) $X$
has the form $X=R\langle\dots,S_i,\dots\rangle;dS_i=s_i$ (iv) $\deg S_{i+1}\ge\deg S_i$ for all
$i\ge1$. (v) The cycles $s_\alpha$ of degree 0 form a minimal system of generators for m. If $\deg
s_\alpha\ge1$ then $s_\alpha$ is not a boundary in $R\langle
S_1,\dots,S_{\alpha-1}\rangle;dS_i=s_i$."

This is the statement on every algebra satisfying (ii)–(v). Here (ii) is `hexact` and `hJ`, which
says that the coefficients which are boundaries form the ideal `𝔪`; (iv) is `hord`; (v) is `hv₁`, by
which no $s_\alpha$ of degree zero lies in the ideal generated by the others, and `hv₂`. The ring is
not assumed to be Noetherian. The existence of such an algebra is
`Resolution.exists_isMinimal_residueField`. -/
@[paper Gul68 "Theorem" "every algebra satisfying (ii)–(v) has the property (i)"]
theorem d_mem_idealSubmodule_maximalIdeal [IsLocalRing P]
    [LocallyFiniteOrderBot G.Variable] (hord : Monotone G.varDegree)
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hv₁ : ∀ i, G.varDegree i = 1 → ∀ p ∈ Ideal.span
      {q | ∃ h ≠ i, G.varDegree h = 1 ∧ ι q = d (G.generator h)}, d (G.generator i) ≠ ι p)
    (hv₂ : ∀ i, 1 < G.varDegree i → ∀ y ∈ G.stage (Finset.Iio i), d y ≠ d (G.generator i))
    (x : A) : d x ∈ idealSubmodule ι (maximalIdeal P) := by
  choose J h1 h2 h3 h4 using exists_isGammaDerivation_dual (d := d) hord hexact hJ hv₁ hv₂
  exact hJ ▸ d_mem_idealSubmodule_of_dual d h1 h3 h4 h2 x

end Differential

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
