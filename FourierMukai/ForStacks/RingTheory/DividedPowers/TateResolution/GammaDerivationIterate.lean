/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationSelf
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StandardBasis
import FourierMukai.Tags.Attribute
import Mathlib.Data.Finsupp.Lex

/-!
# Iterated Γ-derivations and the standard basis

Let `A = P⟨X⟩` be a graded divided power polynomial algebra whose set of variables is linearly
ordered so that the degree $|x|$ is monotone, and let $\vartheta_i$, one for each variable $x_i$,
be Γ-derivations of `A` of degree $-|x_i|$ with $\vartheta_i(x_i)=1$ and $\vartheta_i(x_h)=0$ for
the other variables with $|x_h|\le|x_i|$.  For an exponent sequence `I` with largest index `q` this
file evaluates the composite $\vartheta^I=\vartheta_q^{i_q}\cdots\vartheta_1^{i_1}$ on the
standard basis: it is `1` at $x^{(I)}$ and vanishes at $x^{(H)}$ for `H < I`, where exponent
sequences are compared first by degree and then by the largest index at which they differ.

## Main definitions

* `…GradedDividedPowerPolynomial.lowerSubring`: the subring $P\langle x_h:h<j\rangle$.
* `…GradedDividedPowerPolynomial.lowerTerms`: the span of the elements $t\,x_j^{(k)}x^{(I_{>j})}$
  with `k < I j` and $t\in P\langle x_h:h<j\rangle$.
* `…GradedDividedPowerPolynomial.iterateDual`: the composite $\vartheta^I$.

## Main results

* `…IsGammaDerivation.map_mul_self`: the Leibniz rule
  $\vartheta(xy)=\vartheta(x)y+(-1)^{n|x|}x\vartheta(y)$ for a Γ-derivation of degree $-n$ of `A`.
* `…iterateDual_monomial_self`, `…iterateDual_monomial_of_lt`: the values of $\vartheta^I$ on the
  standard basis.

## Implementation notes

The printed order on the exponent sequences is `toLex (G.weight I, toColex I)`, with Mathlib's
colexicographic order on finitely supported functions.  The induction is on the sum of the
exponents: for `l` the smallest index in `I`, the derivation $\vartheta_l$ maps `lowerTerms I` into
`lowerTerms (I - e_l)` and $x^{(I)}$ to $x^{(I-e_l)}$ up to such terms.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Section 6.3.

## Tags

divided powers, derivation, acyclic closure, standard basis
-/

universe u v w

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

section Self

variable {G : GradedDividedPowerPolynomial 𝒜 γ ι} {n : ℕ} {ϑ : A →ₗ[R] A}

/-- The Leibniz rule $\vartheta(xy)=\vartheta(x)y+(-1)^{n|x|}x\vartheta(y)$ for a Γ-derivation of
degree $-n$ of `P⟨X⟩` into itself, for arbitrary elements `x`, `y`. -/
theorem IsGammaDerivation.map_mul_self (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    (x y : A) : ϑ (x * y) = ϑ x * y + signRingHom 𝒜 n x * ϑ y := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, map_add, add_mul, add_mul]; abel
  | @homogeneous i x =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add, mul_add]; abel
    | @homogeneous j y =>
      have hm := h.map_mul x.2 y.2
      rw [op_smul_eq_mul, op_smul_eq_mul] at hm
      rw [hm, signRingHom_of_mem 𝒜 n i x.2, smul_mul_assoc]
      congr 1
      have hy := h.map_mem y.2
      rcases lt_or_ge j n with hlt | hge
      · rw [eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) hy, zero_mul, mul_zero, smul_zero,
          smul_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [show -((n + m : ℕ) : ℤ) - -(n : ℤ) = -(m : ℤ) by push_cast; ring,
          cohomologicalGrade_neg_natCast] at hy
        rw [mul_eq_signRingHom_mul hy, signRingHom_of_mem 𝒜 m i x.2, smul_mul_assoc, smul_smul,
          ← pow_add, show i * (n + m) + m * i = n * i + 2 * (i * m) by ring, pow_add, pow_mul]
        simp

/-- A Γ-derivation of `P⟨X⟩` into itself is `P`-linear. -/
theorem IsGammaDerivation.map_mul_coefficient
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) (x : A) (p : P) :
    ϑ (x * ι p) = ϑ x * ι p := by
  rw [h.map_mul_self, h.map_coefficient, mul_zero, add_zero]

/-- A Γ-derivation vanishes at `1`. -/
theorem IsGammaDerivation.map_one_self
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) : ϑ 1 = 0 := by
  rw [← map_one ι, h.map_coefficient]

/-- The rule $\vartheta(x^{(k+1)})=\vartheta(x)x^{(k)}$ for a variable `x`, with `k = 0` if `x` has
odd degree. -/
theorem IsGammaDerivation.map_variablePower_succ
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) (j : G.Variable) (k : ℕ)
    (hk : Odd (G.varDegree j) → k + 1 ≤ 1) :
    ϑ (G.variablePower j (k + 1)) = ϑ (G.generator j) * G.variablePower j k := by
  rcases Nat.even_or_odd (G.varDegree j) with hj | hj
  · rw [G.variablePower_of_even hj, G.variablePower_of_even hj,
      h.map_dpow_generator j hj k.succ_ne_zero, op_smul_eq_mul, Nat.succ_sub_one]
  · obtain rfl : k = 0 := by have := hk hj; lia
    simp

end Self

variable (G : GradedDividedPowerPolynomial 𝒜 γ ι) [LinearOrder G.Variable]

/-- The subring $P\langle x_h:h<j\rangle$ of `P⟨X⟩` generated by the coefficients and the divided
powers of the variables below $x_j$. -/
def lowerSubring (j : G.Variable) : Subring A :=
  Subring.closure (Set.range ι ∪
    {x | ∃ h < j, ∃ k, (Odd (G.varDegree h) → k ≤ 1) ∧ x = G.variablePower h k})

variable {G} {j l m : G.Variable}

/-- The coefficients lie in $P\langle x_h:h<j\rangle$. -/
theorem coefficient_mem_lowerSubring (j : G.Variable) (p : P) : ι p ∈ G.lowerSubring j :=
  Subring.subset_closure (Or.inl ⟨p, rfl⟩)

/-- The divided powers of a variable $x_l$ with `l < j` lie in $P\langle x_h:h<j\rangle$. -/
theorem variablePower_mem_lowerSubring (hj : l < j) {k : ℕ} (hk : Odd (G.varDegree l) → k ≤ 1) :
    G.variablePower l k ∈ G.lowerSubring j :=
  Subring.subset_closure (Or.inr ⟨l, hj, k, hk, rfl⟩)

/-- The subrings $P\langle x_h:h<j\rangle$ increase with `j`. -/
theorem lowerSubring_mono (h : l ≤ j) : G.lowerSubring l ≤ G.lowerSubring j :=
  Subring.closure_mono (Set.union_subset_union_right _
    fun _ ⟨i, hi, hk⟩ ↦ ⟨i, hi.trans_le h, hk⟩)

/-- A normal monomial in the variables below $x_j$ lies in $P\langle x_h:h<j\rangle$. -/
theorem monomial_mem_lowerSubring {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν)
    (h : ∀ i ∈ ν.support, i < j) : G.monomial ν ∈ G.lowerSubring j := by
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact variablePower_mem_lowerSubring (h i ((Finset.mem_sort _).1 hi)) (hν i)

/-- A homogeneous element is a `P`-linear combination of normal monomials of its degree. -/
theorem exists_monomialSumMap_eq_of_mem {n : ℕ} {x : A} (hx : x ∈ 𝒜 n) :
    ∃ c : (G.Variable →₀ ℕ) →₀ P,
      (∀ ν ∈ c.support, G.IsAdmissible ν ∧ G.weight ν = n) ∧ G.monomialSumMap c = x := by
  obtain ⟨S, hS⟩ := G.finite_support x
  obtain ⟨c, hc, h⟩ := mem_repSubmodule_iff.1 (stageGrade_le_repSubmodule S n ⟨hx, hS⟩)
  exact ⟨c, fun ν hν ↦ ⟨(hc ν hν).1, (hc ν hν).2.1⟩, h⟩

/-- A homogeneous element of degree `n` lies in $P\langle x_h:h<j\rangle$ if every variable of
degree at most `n` is below $x_j$. -/
theorem mem_lowerSubring_of_mem {n : ℕ} {x : A} (hx : x ∈ 𝒜 n)
    (h : ∀ i, G.varDegree i ≤ n → i < j) : x ∈ G.lowerSubring j := by
  obtain ⟨c, hc, rfl⟩ := G.exists_monomialSumMap_eq_of_mem hx
  rw [monomialSumMap_apply]
  refine sum_mem fun ν hν ↦ mul_mem (monomial_mem_lowerSubring (hc ν hν).1 fun i hi ↦ h i ?_)
    (coefficient_mem_lowerSubring j _)
  exact (varDegree_le_weight hi).trans (hc ν hν).2.le

/-- The grading signs preserve $P\langle x_h:h<j\rangle$. -/
theorem signRingHom_mem_lowerSubring (n : ℕ) {x : A} (hx : x ∈ G.lowerSubring j) :
    signRingHom 𝒜 n x ∈ G.lowerSubring j := by
  have smul_mem (r : R) {y : A} (hy : y ∈ G.lowerSubring j) : r • y ∈ G.lowerSubring j := by
    rw [Algebra.smul_def, ← ι.commutes r]
    exact mul_mem (coefficient_mem_lowerSubring j _) hy
  refine (Subring.closure_le (t := (G.lowerSubring j).comap (signRingHom 𝒜 n))).2 ?_ hx
  rintro _ (⟨p, rfl⟩ | ⟨i, hi, k, hk, rfl⟩)
  · rw [SetLike.mem_coe, Subring.mem_comap, signRingHom_of_mem 𝒜 n 0 (G.coefficient_mem p)]
    exact smul_mem _ (coefficient_mem_lowerSubring j p)
  · rw [SetLike.mem_coe, Subring.mem_comap,
      signRingHom_of_mem 𝒜 n _ (G.variablePower_mem_grade i k hk)]
    exact smul_mem _ (variablePower_mem_lowerSubring hi hk)


/-- The `R`-span of the elements $t\,x_j^{(k)}x^{(I_{>j})}$, for a variable $x_j$, `k < I j`, an
element `t` of $P\langle x_h:h<j\rangle$ and $I_{>j}$ the part of `I` above `j`. It contains the
normal monomials $x^{(H)}$ for which `H` is smaller than `I` at the largest index at which they
differ. -/
def lowerTerms (G : GradedDividedPowerPolynomial 𝒜 γ ι) [LinearOrder G.Variable]
    (I : G.Variable →₀ ℕ) : Submodule R A :=
  Submodule.span R {x | ∃ j, ∃ k < I j, ∃ t ∈ G.lowerSubring j,
    x = t * G.variablePower j k * G.monomial (I.filter (j < ·))}

/-- The elements $t\,x_j^{(k)}x^{(I_{>j})}$ with `k < I j` lie in `lowerTerms I`. -/
theorem mul_mem_lowerTerms {I : G.Variable →₀ ℕ} {k : ℕ} (hk : k < I j) {t : A}
    (ht : t ∈ G.lowerSubring j) :
    t * G.variablePower j k * G.monomial (I.filter (j < ·)) ∈ G.lowerTerms I :=
  Submodule.subset_span ⟨j, k, hk, t, ht, rfl⟩

/-- `lowerTerms I` is stable under left multiplication by the elements which lie in
$P\langle x_h:h<i\rangle$ for every index `i` of `I`. -/
theorem mul_left_mem_lowerTerms {I : G.Variable →₀ ℕ} {a z : A}
    (ha : ∀ i ∈ I.support, a ∈ G.lowerSubring i) (hz : z ∈ G.lowerTerms I) :
    a * z ∈ G.lowerTerms I := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, k, hk, t, ht, rfl⟩ := hz
    rw [← mul_assoc, ← mul_assoc]
    exact mul_mem_lowerTerms hk (mul_mem (ha i (Finsupp.mem_support_iff.2 (by lia))) ht)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add z z' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul r z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

/-- Comparison of `lowerTerms` for two exponent sequences. -/
theorem lowerTerms_mono {I I' : G.Variable →₀ ℕ}
    (h : ∀ i ∈ I'.support, I' i ≤ I i ∧ I'.filter (i < ·) = I.filter (i < ·)) :
    G.lowerTerms I' ≤ G.lowerTerms I := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, k, hk, t, ht, rfl⟩
  obtain ⟨h1, h2⟩ := h i (Finsupp.mem_support_iff.2 (by lia))
  rw [h2]
  exact mul_mem_lowerTerms (hk.trans_le h1) ht

section Dual

variable {ϑ : A →ₗ[R] A}

/-- A Γ-derivation of degree $-|x_l|$ sends a variable $x_i$ into $P\langle x_h:h<i\rangle$. -/
theorem IsGammaDerivation.map_generator_mem_lowerSubring (hord : Monotone G.varDegree)
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ)
    (i : G.Variable) : ϑ (G.generator i) ∈ G.lowerSubring i := by
  have hi := h.map_mem (G.generator_mem_grade i)
  rcases lt_or_ge (G.varDegree i) (G.varDegree l) with hlt | hge
  · rw [eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) hi]
    exact zero_mem _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
    rw [hm, show -((G.varDegree l + m : ℕ) : ℤ) - -(G.varDegree l : ℤ) = -(m : ℤ) by
      push_cast; ring, cohomologicalGrade_neg_natCast] at hi
    refine mem_lowerSubring_of_mem hi fun a ha ↦ hord.reflect_lt ?_
    have := G.varDegree_pos l
    lia

/-- A Γ-derivation of degree $-|x_l|$ preserves $P\langle x_h:h<j\rangle$. -/
theorem IsGammaDerivation.map_mem_lowerSubring (hord : Monotone G.varDegree)
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ) {x : A}
    (hx : x ∈ G.lowerSubring j) : ϑ x ∈ G.lowerSubring j := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | ⟨i, hi, k, hk, rfl⟩
    · rw [h.map_coefficient]; exact zero_mem _
    · cases k with
      | zero => rw [variablePower_zero, h.map_one_self]; exact zero_mem _
      | succ k =>
        rw [h.map_variablePower_succ i k hk]
        exact mul_mem (lowerSubring_mono hi.le (h.map_generator_mem_lowerSubring hord i))
          (variablePower_mem_lowerSubring hi fun ho ↦ (Nat.le_succ k).trans (hk ho))
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [h.map_one_self]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [h.map_mul_self]
    exact add_mem (mul_mem hx hy') (mul_mem (signRingHom_mem_lowerSubring _ hx') hy)

/-- A Γ-derivation vanishing at the variables below $x_l$ vanishes on $P\langle x_h:h<l\rangle$. -/
theorem IsGammaDerivation.map_eq_zero_of_mem_lowerSubring
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ)
    (h0 : ∀ i < l, ϑ (G.generator i) = 0) {x : A} (hx : x ∈ G.lowerSubring l) : ϑ x = 0 := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | ⟨i, hi, k, hk, rfl⟩
    · exact h.map_coefficient p
    · cases k with
      | zero => rw [variablePower_zero, h.map_one_self]
      | succ k => rw [h.map_variablePower_succ i k hk, h0 i hi, zero_mul]
  | zero => exact map_zero _
  | one => exact h.map_one_self
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | mul x y _ _ hx hy => rw [h.map_mul_self, hx, hy, zero_mul, mul_zero, add_zero]

/-- A Γ-derivation of degree $-|x_l|$ sends the normal monomial $x^{(I)}$ into `lowerTerms I`. -/
theorem IsGammaDerivation.map_monomial_mem_lowerTerms (hord : Monotone G.varDegree)
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ)
    (I : G.Variable →₀ ℕ) (hI : G.IsAdmissible I) : ϑ (G.monomial I) ∈ G.lowerTerms I := by
  induction I using Finsupp.induction_on_min with
  | zero => rw [monomial_zero, h.map_one_self]; exact Submodule.zero_mem _
  | single_add i k I hi hk ih =>
    have hIi : I i = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hi i hm).false
    have hk' : Odd (G.varDegree i) → k ≤ 1 := fun ho ↦ by simpa [hIi] using hI i ho
    have hI' : G.IsAdmissible I := fun a ha ↦ (by simp : I a ≤ (Finsupp.single i k + I) a).trans
      (hI a ha)
    have hf (a : G.Variable) (ha : i ≤ a) :
        (Finsupp.single i k + I).filter (a < ·) = I.filter (a < ·) := by
      rw [Finsupp.filter_add, Finsupp.filter_single_of_neg _ ha.not_gt, zero_add]
    rw [monomial_single_add hi, h.map_mul_self]
    refine Submodule.add_mem _ ?_ ?_
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have := mul_mem_lowerTerms (I := Finsupp.single i (k + 1) + I) (j := i) (k := k)
        (by simp [hIi]) (h.map_generator_mem_lowerSubring hord i)
      rwa [hf i le_rfl, Finsupp.filter_eq_self_iff _ _ |>.2
        fun a ha ↦ hi a (Finsupp.mem_support_iff.2 ha), ← h.map_variablePower_succ i k hk'] at this
    · refine lowerTerms_mono (I' := I) (fun a ha ↦ ⟨by simp, (hf a (hi a ha).le).symm⟩)
        (mul_left_mem_lowerTerms (fun a ha ↦ signRingHom_mem_lowerSubring _
          (variablePower_mem_lowerSubring (hi a ha) hk')) (ih hI'))

/-- `lowerTerms` increases when an exponent at a smaller index is added. -/
theorem lowerTerms_le_single_add {ν : G.Variable →₀ ℕ} (hν : ∀ i ∈ ν.support, l < i) (k : ℕ) :
    G.lowerTerms ν ≤ G.lowerTerms (Finsupp.single l k + ν) :=
  lowerTerms_mono fun i hi ↦ ⟨by simp, (filter_single_add (hν i hi).le k).symm⟩

/-- An index of the part of an exponent sequence above `i` is larger than `i`. -/
theorem lt_of_mem_support_filter {ν : G.Variable →₀ ℕ} {i a : G.Variable}
    (ha : a ∈ (ν.filter (i < ·)).support) : i < a := by
  by_contra hn
  exact Finsupp.mem_support_iff.1 ha (Finsupp.filter_apply_neg (i < ·) ν hn)

/-- The lower terms of the part of an exponent sequence above `i` are lower terms of the sequence.
-/
theorem lowerTerms_filter_le (i : G.Variable) (ν : G.Variable →₀ ℕ) :
    G.lowerTerms (ν.filter (i < ·)) ≤ G.lowerTerms ν := by
  refine lowerTerms_mono fun a ha ↦ ⟨?_, ?_⟩
  · rw [Finsupp.filter_apply]
    split_ifs <;> simp
  · have hia : i < a := lt_of_mem_support_filter ha
    ext b
    simp only [Finsupp.filter_apply]
    split_ifs with hab hib
    · rfl
    · exact absurd (hia.trans hab) hib
    · rfl

/-- For `l` the smallest index, $\vartheta_l(t\,x_i^{(m)})\,x^{(I_{>i})}$ lies in `lowerTerms (I -
e_l)` when `m < I i` and $t\in P\langle x_h:h<i\rangle$. -/
theorem IsGammaDerivation.map_mul_variablePower_mem_lowerTerms (hord : Monotone G.varDegree)
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ)
    (h1 : ϑ (G.generator l) = 1) (h0 : ∀ i < l, ϑ (G.generator i) = 0) {k : ℕ}
    {ν : G.Variable →₀ ℕ} (hνl : ν l = 0) {i : G.Variable} (hli : l ≤ i) {m : ℕ}
    (hm : m < (Finsupp.single l (k + 1) + ν) i) (hmi : Odd (G.varDegree i) → m ≤ 1) {t : A}
    (ht : t ∈ G.lowerSubring i) :
    ϑ (t * G.variablePower i m) * G.monomial (ν.filter (i < ·)) ∈
      G.lowerTerms (Finsupp.single l k + ν) := by
  have key {s : A} (hs : s ∈ G.lowerSubring i) {m' : ℕ} (hm' : m' < (Finsupp.single l k + ν) i) :
      s * G.variablePower i m' * G.monomial (ν.filter (i < ·)) ∈
        G.lowerTerms (Finsupp.single l k + ν) := by
    rw [← filter_single_add hli k]
    exact mul_mem_lowerTerms hm' hs
  have hσ := signRingHom_mem_lowerSubring (G.varDegree l) ht
  rw [h.map_mul_self, add_mul]
  rcases hli.eq_or_lt with rfl | hlt
  · rw [h.map_eq_zero_of_mem_lowerSubring h0 ht, zero_mul, zero_mul, zero_add]
    cases m with
    | zero => rw [variablePower_zero, h.map_one_self, mul_zero, zero_mul]; exact zero_mem _
    | succ m =>
      rw [h.map_variablePower_succ _ m hmi, h1, one_mul]
      exact key hσ (by simpa [hνl] using hm)
  · have hi (k : ℕ) : (Finsupp.single l k + ν) i = ν i := by
      simp [Finsupp.single_eq_of_ne hlt.ne']
    rw [hi] at hm
    refine add_mem (key (h.map_mem_lowerSubring hord ht) (by rwa [hi])) ?_
    cases m with
    | zero => rw [variablePower_zero, h.map_one_self, mul_zero, zero_mul]; exact zero_mem _
    | succ m =>
      rw [h.map_variablePower_succ _ m hmi, ← mul_assoc]
      exact key (mul_mem hσ (h.map_generator_mem_lowerSubring hord i)) (by rw [hi]; lia)

/-- For `l` the smallest index, $\vartheta_l$ maps `lowerTerms I` into `lowerTerms (I - e_l)`. -/
theorem IsGammaDerivation.map_mem_lowerTerms (hord : Monotone G.varDegree)
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ)
    (h1 : ϑ (G.generator l) = 1) (h0 : ∀ i < l, ϑ (G.generator i) = 0) {k : ℕ}
    {ν : G.Variable →₀ ℕ} (hν : ∀ i ∈ ν.support, l < i)
    (hI : G.IsAdmissible (Finsupp.single l (k + 1) + ν)) {z : A}
    (hz : z ∈ G.lowerTerms (Finsupp.single l (k + 1) + ν)) :
    ϑ z ∈ G.lowerTerms (Finsupp.single l k + ν) := by
  have hνl : ν l = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν l hm).false
  have hν' : G.IsAdmissible ν := fun a ha ↦ (by simp : ν a ≤ _).trans (hI a ha)
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z z' _ _ hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
  | smul r z _ hz => rw [map_smul]; exact Submodule.smul_mem _ r hz
  | mem z hz =>
    obtain ⟨i, m, hm, t, ht, rfl⟩ := hz
    have hmi : Odd (G.varDegree i) → m ≤ 1 := fun ho ↦ hm.le.trans (hI i ho)
    have hli : l ≤ i := by
      by_contra! hlt
      have hi0 : ν i = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν i hm).not_gt hlt
      simp [hi0, Finsupp.single_eq_of_ne hlt.ne] at hm
    have hy : signRingHom 𝒜 (G.varDegree l) (t * G.variablePower i m) *
        ϑ (G.monomial (ν.filter (i < ·))) ∈ G.lowerTerms (ν.filter (i < ·)) := by
      refine mul_left_mem_lowerTerms (fun a ha ↦ signRingHom_mem_lowerSubring _ ?_)
        (h.map_monomial_mem_lowerTerms hord _ fun a ha ↦ le_trans ?_ (hν' a ha))
      · have hia : i < a := lt_of_mem_support_filter ha
        exact mul_mem (lowerSubring_mono hia.le ht) (variablePower_mem_lowerSubring hia hmi)
      · rw [Finsupp.filter_apply]
        split_ifs <;> simp
    rw [filter_single_add hli, h.map_mul_self]
    exact Submodule.add_mem _
      (h.map_mul_variablePower_mem_lowerTerms hord h1 h0 hνl hli hm hmi ht)
      (lowerTerms_le_single_add hν k (lowerTerms_filter_le i ν hy))

/-- For `l` the smallest index, $\vartheta_l(x^{(I)})$ is $x^{(I-e_l)}$ up to `lowerTerms (I -
e_l)`. -/
theorem IsGammaDerivation.map_monomial_sub_mem_lowerTerms (hord : Monotone G.varDegree)
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree l : ℤ)) ϑ)
    (h1 : ϑ (G.generator l) = 1) {k : ℕ} {ν : G.Variable →₀ ℕ} (hν : ∀ i ∈ ν.support, l < i)
    (hI : G.IsAdmissible (Finsupp.single l (k + 1) + ν)) :
    ϑ (G.monomial (Finsupp.single l (k + 1) + ν)) - G.monomial (Finsupp.single l k + ν) ∈
      G.lowerTerms (Finsupp.single l k + ν) := by
  have hk : Odd (G.varDegree l) → k + 1 ≤ 1 := fun ho ↦ (by simp : k + 1 ≤ _).trans (hI l ho)
  have hν' : G.IsAdmissible ν := fun a ha ↦ (by simp : ν a ≤ _).trans (hI a ha)
  rw [monomial_single_add hν, monomial_single_add hν, h.map_mul_self,
    h.map_variablePower_succ l k hk, h1, one_mul, add_sub_cancel_left]
  exact lowerTerms_le_single_add hν k (mul_left_mem_lowerTerms
    (fun i hi ↦ signRingHom_mem_lowerSubring _ (variablePower_mem_lowerSubring (hν i hi) hk))
    (h.map_monomial_mem_lowerTerms hord ν hν'))

end Dual

/-- The composite $\vartheta^I=\vartheta_q^{i_q}\cdots\vartheta_1^{i_1}$ of a family of
endomorphisms indexed by the variables, for an exponent sequence `I`: the largest index is applied
last ([Avr98, Lemma 6.3.3 (3)]). -/
def iterateDual (ϑ : G.Variable → Module.End R A) (I : G.Variable →₀ ℕ) : Module.End R A :=
  ((I.support.sort.map fun j ↦ ϑ j ^ I j).reverse).prod

@[simp]
theorem iterateDual_zero (ϑ : G.Variable → Module.End R A) : iterateDual ϑ 0 = 1 := by
  simp [iterateDual]

/-- The composite $\vartheta^I$ for an exponent sequence with smallest index `l`. -/
theorem iterateDual_single_add (ϑ : G.Variable → Module.End R A) {ν : G.Variable →₀ ℕ}
    (hν : ∀ i ∈ ν.support, l < i) (k : ℕ) :
    iterateDual ϑ (Finsupp.single l k + ν) = iterateDual ϑ ν * ϑ l ^ k := by
  have hl : l ∉ ν.support := fun hm ↦ (hν l hm).false
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hs : (Finsupp.single l k + ν).support = Finset.cons l ν.support hl := by
    rw [Finsupp.support_single_add hl hk]
  have hsort : (Finset.cons l ν.support hl).sort = l :: ν.support.sort :=
    Finset.sort_cons _ (fun b hb ↦ (hν b hb).le) hl
  rw [iterateDual, hs, hsort, List.map_cons, List.reverse_cons, List.prod_append,
    List.prod_singleton, iterateDual]
  congr 3
  · refine List.map_congr_left fun i hi ↦ ?_
    have : l < i := hν i ((Finset.mem_sort _).1 hi)
    simp [Finsupp.single_eq_of_ne this.ne']
  · simp [Finsupp.notMem_support_iff.1 hl]

/-- The first derivation applied in $\vartheta^I$ is $\vartheta_l$, for `l` the smallest index of
`I`. -/
theorem iterateDual_single_succ_add (ϑ : G.Variable → Module.End R A) {ν : G.Variable →₀ ℕ}
    (hν : ∀ i ∈ ν.support, l < i) (k : ℕ) (x : A) :
    iterateDual ϑ (Finsupp.single l (k + 1) + ν) x =
      iterateDual ϑ (Finsupp.single l k + ν) (ϑ l x) := by
  rw [iterateDual_single_add ϑ hν, iterateDual_single_add ϑ hν, pow_succ, ← mul_assoc,
    Module.End.mul_apply]

/-- Induction on the sum of the exponents, raising the exponent at the smallest index. -/
theorem induction_on_single_add {p : (G.Variable →₀ ℕ) → Prop} (I : G.Variable →₀ ℕ) (h0 : p 0)
    (hs : ∀ (l : G.Variable) (k : ℕ) (ν : G.Variable →₀ ℕ), (∀ i ∈ ν.support, l < i) →
      p (Finsupp.single l k + ν) → p (Finsupp.single l (k + 1) + ν)) : p I := by
  induction I using Finsupp.induction_on_min with
  | zero => exact h0
  | single_add l k ν hν _ ih =>
    clear * - hs hν ih
    induction k with
    | zero => simpa using ih
    | succ k hk => exact hs l k ν hν hk

section Iterate

variable {ϑ : G.Variable → Module.End R A}

/-- The composite $\vartheta^I$ vanishes on `lowerTerms I` and is `1` at $x^{(I)}$. -/
theorem iterateDual_lowerTerms_and_monomial (hord : Monotone G.varDegree)
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (h1 : ∀ i, ϑ i (G.generator i) = 1)
    (h0 : ∀ i h, h ≠ i → G.varDegree h ≤ G.varDegree i → ϑ i (G.generator h) = 0)
    (I : G.Variable →₀ ℕ) (hI : G.IsAdmissible I) :
    (∀ z ∈ G.lowerTerms I, iterateDual ϑ I z = 0) ∧ iterateDual ϑ I (G.monomial I) = 1 := by
  induction I using induction_on_single_add with
  | h0 =>
    refine ⟨fun z hz ↦ ?_, by simp⟩
    have : G.lowerTerms 0 = ⊥ := by simp [lowerTerms]
    rw [this, Submodule.mem_bot] at hz
    rw [hz, map_zero]
  | hs l k ν hν ih =>
    have hI' : G.IsAdmissible (Finsupp.single l k + ν) := fun a ha ↦ le_trans (by
      rw [Finsupp.add_apply, Finsupp.add_apply]
      gcongr
      exact Finsupp.single_le_single.2 k.le_succ a) (hI a ha)
    obtain ⟨ih1, ih2⟩ := ih hI'
    have hlow i (hi : i < l) : ϑ l (G.generator i) = 0 := h0 l i hi.ne (hord hi.le)
    constructor
    · intro z hz
      rw [iterateDual_single_succ_add ϑ hν]
      exact ih1 _ ((hϑ l).map_mem_lowerTerms hord (h1 l) hlow hν hI hz)
    · rw [iterateDual_single_succ_add ϑ hν, ← ih2, ← sub_eq_zero, ← map_sub]
      exact ih1 _ ((hϑ l).map_monomial_sub_mem_lowerTerms hord (h1 l) hν hI)

/-- **Lemma 6.3.3 (3)** [Avr98], for `H = I`: $\vartheta^I(x^{(I)})=1$.

Source statement: "If $A\langle X\rangle$ is an acyclic closure of $k$ over $A$, then there exist
$A$–linear chain Γ-derivations $\vartheta_i\colon A\langle X\rangle\to A\langle X\rangle$ for
$i\ge1$, such that: (1) $\vartheta_i(x_h)=0$ for $|x_h|\le|x_i|$ and $h\ne i$, and
$\vartheta_i(x_h)=1$ for $h=i$. (2) Each $\vartheta_i$ is unique up to an $A$–linear Γ-derivation
homotopy. (3) When $I$ is an indexing sequence, $q$ is such that $i_j=0$ for $j>q$,
$\vartheta^I=\vartheta_q^{i_q}\cdots\vartheta_1^{i_1}$, and $H$ is an indexing sequence, then
$\vartheta^Ix^{(H)}=0$ for $H<I$ and $\vartheta^Ix^{(H)}=1$ for $H=I$."

The derivations $\vartheta_i$ are any Γ-derivations satisfying (1). The print's `A` is the ring `P`,
in degree zero, and its $A\langle X\rangle$ is `A`. -/
@[paper Avr98 "6.3.3" "(3) for H = I, coefficients in degree 0"]
theorem iterateDual_monomial_self (hord : Monotone G.varDegree)
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (h1 : ∀ i, ϑ i (G.generator i) = 1)
    (h0 : ∀ i h, h ≠ i → G.varDegree h ≤ G.varDegree i → ϑ i (G.generator h) = 0)
    {I : G.Variable →₀ ℕ} (hI : G.IsAdmissible I) : iterateDual ϑ I (G.monomial I) = 1 :=
  (iterateDual_lowerTerms_and_monomial hord hϑ h1 h0 I hI).2

/-- If `H` is smaller than `I` at the largest index at which they differ, then $x^{(H)}$ lies in
`lowerTerms I`. -/
theorem monomial_mem_lowerTerms {H I : G.Variable →₀ ℕ} (hH : G.IsAdmissible H)
    (h : toColex H < toColex I) : G.monomial H ∈ G.lowerTerms I := by
  obtain ⟨j, hj, hlt⟩ := Finsupp.Colex.lt_iff.1 h
  rw [ofColex_toColex, ofColex_toColex] at hlt
  have hf : H.filter (j < ·) = I.filter (j < ·) := by
    ext i
    simp only [Finsupp.filter_apply]
    split_ifs with hi
    · exact hj i hi
    · rfl
  rw [monomial_eq_filter_mul H j, hf]
  refine mul_mem_lowerTerms hlt (monomial_mem_lowerSubring (fun i hi ↦ le_trans ?_ (hH i hi)) ?_)
  · rw [Finsupp.filter_apply]
    split_ifs <;> simp
  · intro i hi
    by_contra hn
    exact Finsupp.mem_support_iff.1 hi (Finsupp.filter_apply_neg (· < j) H hn)

/-- The composite $\vartheta^I$ vanishes at $x^{(H)}$ if `H` is smaller than `I` at the largest
index at which they differ, whatever the degrees of `H` and `I`. -/
theorem iterateDual_monomial_of_toColex_lt (hord : Monotone G.varDegree)
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (h1 : ∀ i, ϑ i (G.generator i) = 1)
    (h0 : ∀ i h, h ≠ i → G.varDegree h ≤ G.varDegree i → ϑ i (G.generator h) = 0)
    {H I : G.Variable →₀ ℕ} (hH : G.IsAdmissible H) (hI : G.IsAdmissible I)
    (h : toColex H < toColex I) : iterateDual ϑ I (G.monomial H) = 0 :=
  (iterateDual_lowerTerms_and_monomial hord hϑ h1 h0 I hI).1 _ (monomial_mem_lowerTerms hH h)

/-- The composite $\vartheta^I$ has homological degree $-|I|$. -/
theorem iterateDual_mem_cohomologicalGrade
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (I : G.Variable →₀ ℕ) {q : ℤ} {x : A} (hx : x ∈ cohomologicalGrade 𝒜 q) :
    iterateDual ϑ I x ∈ cohomologicalGrade 𝒜 (q + G.weight I) := by
  induction I using induction_on_single_add generalizing q x with
  | h0 => simpa using hx
  | hs l k ν hν ih =>
    have hνl : ν l = 0 := Finsupp.notMem_support_iff.1 fun hm ↦ (hν l hm).false
    rw [iterateDual_single_succ_add ϑ hν]
    convert ih ((hϑ l).map_mem_cohomologicalGrade hx) using 2
    rw [add_comm _ ν, add_comm _ ν, weight_add_single hνl, weight_add_single hνl]
    push_cast
    ring

/-- **Lemma 6.3.3 (3)** [Avr98], for `H < I`: $\vartheta^I(x^{(H)})=0$. The order compares the
degrees first, then the exponents at the largest index at which the sequences differ.

Source statement: "If $A\langle X\rangle$ is an acyclic closure of $k$ over $A$, then there exist
$A$–linear chain Γ-derivations $\vartheta_i\colon A\langle X\rangle\to A\langle X\rangle$ for
$i\ge1$, such that: (1) $\vartheta_i(x_h)=0$ for $|x_h|\le|x_i|$ and $h\ne i$, and
$\vartheta_i(x_h)=1$ for $h=i$. (2) Each $\vartheta_i$ is unique up to an $A$–linear Γ-derivation
homotopy. (3) When $I$ is an indexing sequence, $q$ is such that $i_j=0$ for $j>q$,
$\vartheta^I=\vartheta_q^{i_q}\cdots\vartheta_1^{i_1}$, and $H$ is an indexing sequence, then
$\vartheta^Ix^{(H)}=0$ for $H<I$ and $\vartheta^Ix^{(H)}=1$ for $H=I$."

The derivations $\vartheta_i$ are any Γ-derivations satisfying (1). The print's `A` is the ring `P`,
in degree zero, and its $A\langle X\rangle$ is `A`. -/
@[paper Avr98 "6.3.3" "(3) for H < I, coefficients in degree 0"]
theorem iterateDual_monomial_of_lt (hord : Monotone G.varDegree)
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (h1 : ∀ i, ϑ i (G.generator i) = 1)
    (h0 : ∀ i h, h ≠ i → G.varDegree h ≤ G.varDegree i → ϑ i (G.generator h) = 0)
    {H I : G.Variable →₀ ℕ} (hH : G.IsAdmissible H) (hI : G.IsAdmissible I)
    (h : toLex (G.weight H, toColex H) < toLex (G.weight I, toColex I)) :
    iterateDual ϑ I (G.monomial H) = 0 := by
  rcases Prod.Lex.toLex_lt_toLex.1 h with hlt | ⟨-, hlt⟩
  · have hm := iterateDual_mem_cohomologicalGrade hϑ I (q := -(G.weight H : ℤ))
      ((cohomologicalGrade_neg_natCast 𝒜 _).symm ▸ monomial_mem_grade hH)
    exact eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by simp only at hlt; lia) hm
  · exact iterateDual_monomial_of_toColex_lt hord hϑ h1 h0 hH hI hlt

/-- The composite $\vartheta^I$ is `P`-linear. -/
theorem iterateDual_mul_coefficient
    (hϑ : ∀ i, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(G.varDegree i : ℤ)) (ϑ i))
    (I : G.Variable →₀ ℕ) (x : A) (p : P) :
    iterateDual ϑ I (x * ι p) = iterateDual ϑ I x * ι p := by
  induction I using induction_on_single_add generalizing x with
  | h0 => simp
  | hs l k ν hν ih =>
    rw [iterateDual_single_succ_add ϑ hν, iterateDual_single_succ_add ϑ hν,
      (hϑ l).map_mul_coefficient, ih]

/-- If the $\vartheta_i$ are chain Γ-derivations, $\vartheta^I$ commutes with the differential up to
a scalar, the sign $(-1)^{|I|}$. -/
theorem exists_iterateDual_d_eq_smul (d : A →ₗ[R] A)
    (hd : ∀ i, d ∘ₗ ϑ i = DifferentialGraded.gradedSign R (G.varDegree i) • (ϑ i ∘ₗ d))
    (I : G.Variable →₀ ℕ) (x : A) :
    ∃ s : R, iterateDual ϑ I (d x) = s • d (iterateDual ϑ I x) := by
  induction I using induction_on_single_add generalizing x with
  | h0 => exact ⟨1, by simp⟩
  | hs l k ν hν ih =>
    have hl : ϑ l (d x) = DifferentialGraded.gradedSign R (G.varDegree l) • d (ϑ l x) := by
      have := LinearMap.congr_fun (hd l) x
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply] at this
      rw [this, smul_smul, DifferentialGraded.gradedSign, ← mul_pow, neg_mul_neg, one_mul,
        one_pow, one_smul]
    obtain ⟨s, hs⟩ := ih (ϑ l x)
    refine ⟨DifferentialGraded.gradedSign R (G.varDegree l) * s, ?_⟩
    rw [iterateDual_single_succ_add ϑ hν, iterateDual_single_succ_add ϑ hν, hl, map_smul, hs,
      smul_smul]

end Iterate

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
