/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertSamuel/DimensionTheorem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.ShortExact
public import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The dimension of a Noetherian local ring

## Main results

* `IsLocalRing.ringKrullDim_eq_tfae`: the Krull dimension, the degree of the Hilbert–Samuel function
  and the least number of generators of an ideal of definition agree.

## References

* [Stacks Project, Tag 00KQ](https://stacks.math.columbia.edu/tag/00KQ)

## Tags

Krull dimension, Hilbert–Samuel function, system of parameters, ideal of definition,
Noetherian local ring
-/

@[expose] public section

namespace DCAG.HilbertSamuel

open Filter Finset IsLocalRing Polynomial
open HilbertFunction.NumericalPoly

universe u

/-! ### Integral combinations of binomial polynomials -/

/-- The coefficient of `X ^ r` in `∑_{i ≤ r} a i (X choose i)` is `a r / r!`. -/
private lemma coeff_binomSum_self (r : ℕ) (a : ℕ → ℤ) :
    (binomSum r a).coeff r = (a r : ℚ) * ((r.factorial : ℚ))⁻¹ := by
  have hm : (descPochhammer ℚ r).coeff r = 1 := by
    simpa [Monic, leadingCoeff, descPochhammer_natDegree] using monic_descPochhammer ℚ r
  rw [binomSum, Finset.sum_range_succ, coeff_add,
    coeff_eq_zero_of_degree_lt (degree_sum_binomPoly_lt r a), binomPoly, coeff_C_mul, coeff_C_mul,
    hm, zero_add, mul_one]

/-- A combination of binomial polynomials of degree at most `m` is a combination of the first
`m + 1` binomial polynomials. -/
private lemma exists_binomSum_eq (r : ℕ) (a : ℕ → ℤ) (m : ℕ)
    (h : (binomSum r a).degree ≤ (m : WithBot ℕ)) : ∃ c : ℕ → ℤ, binomSum r a = binomSum m c := by
  induction r with
  | zero =>
    refine ⟨fun i ↦ if i = 0 then a 0 else 0, ?_⟩
    simp [binomSum, Finset.sum_range_succ']
  | succ r ih =>
    rcases le_or_gt (r + 1) m with hm | hm
    · refine ⟨fun i ↦ if i < r + 2 then a i else 0, ?_⟩
      rw [binomSum, binomSum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
        fun i _ hi ↦ by simp [Finset.mem_range.not.mp hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    · have hcoeff := coeff_eq_zero_of_degree_lt (h.trans_lt (Nat.cast_lt.mpr hm))
      rw [coeff_binomSum_self] at hcoeff
      have ha : a (r + 1) = 0 := by
        exact_mod_cast (mul_eq_zero.mp hcoeff).resolve_right (by positivity)
      have heq : binomSum (r + 1) a = binomSum r a := by
        simp [binomSum, Finset.sum_range_succ _ (r + 1), ha]
      exact heq ▸ ih (heq ▸ h)

/-- If `P(n + 1) ≤ P(n) + Q(n + 1)` for large `n`, where `Q` is an integral combination of the
binomial polynomials `X choose i` for `i ≤ k` and `P` has nonnegative leading coefficient, then
`P` has degree at most `k + 1`. -/
private lemma degree_le_of_eventually_eval_succ_le {P : ℚ[X]} (hP : 0 ≤ P.leadingCoeff) (k : ℕ)
    (c : ℕ → ℤ) (h : ∀ᶠ n : ℕ in atTop,
      P.eval ((n + 1 : ℕ) : ℚ) ≤ P.eval (n : ℚ) + (binomSum k c).eval ((n + 1 : ℕ) : ℚ)) :
    P.degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
  -- `S(n + 1) - S(n) = Q(n + 1)`, so that `P - S` does not increase.
  let S : ℚ[X] := ∑ i ∈ range (k + 1), C (c i : ℚ) * (binomPoly (i + 1) + binomPoly i)
  have hS (n : ℕ) :
      S.eval ((n + 1 : ℕ) : ℚ) = S.eval (n : ℚ) + (binomSum k c).eval ((n + 1 : ℕ) : ℚ) := by
    simp only [S, binomSum, eval_finsetSum, eval_mul, eval_C, eval_add, binomPoly_eval,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hSdeg : S.degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_add_le _ _)).trans ?_)
    have := mem_range.mp hi
    rw [zero_add, binomPoly_degree, binomPoly_degree]
    exact max_le (Nat.cast_le.mpr (by lia)) (Nat.cast_le.mpr (by lia))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hle (n : ℕ) (hn : N ≤ n) :
      P.eval (n : ℚ) ≤ S.eval (n : ℚ) + (P.eval (N : ℚ) - S.eval (N : ℚ)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => linarith [hN n hn, hS n]
  rcases eq_or_ne S 0 with h0 | h0
  · have hC := degree_le_of_eventually_eval_le_add (p := P) (q := 1)
      (c := P.eval (N : ℚ) - S.eval (N : ℚ) - 1)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [h0] using hle n hn⟩) one_ne_zero hP
    exact hC.trans (degree_one_le.trans (Nat.cast_le.mpr (Nat.zero_le _)))
  · exact (degree_le_of_eventually_eval_le_add (eventually_atTop.mpr ⟨N, hle⟩) h0 hP).trans hSdeg

/-! ### The Hilbert–Samuel function of a quotient ring -/

/-- Over a quotient ring, the `R`-length and the `R ⧸ J`-length of `(R ⧸ J) ⧸ I (R ⧸ J)` agree,
and the ideal may be replaced by its image. -/
theorem length_quotient_smul_top {R : Type*} [CommRing R] (J I : Ideal R) :
    Module.length R ((R ⧸ J) ⧸ (I • (⊤ : Submodule R (R ⧸ J)))) =
      Module.length (R ⧸ J) ((R ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := by
  rw [Ideal.smul_top_eq_map, Ideal.Quotient.algebraMap_eq,
    (Submodule.Quotient.restrictScalarsEquiv R (I.map (Ideal.Quotient.mk J))).length_eq]
  exact Module.length_eq_of_surjective Ideal.Quotient.mk_surjective

/-- `(R/J)/(A (R/J))` and `R/(A + J)` have the same length over `R`. -/
theorem length_quotient_sup_eq {R : Type*} [CommRing R] (J A : Ideal R) :
    Module.length R ((R ⧸ J) ⧸ (A • (⊤ : Submodule R (R ⧸ J)))) =
      Module.length R (R ⧸ (A ⊔ J)) := by
  have h : A • (⊤ : Submodule R (R ⧸ J)) = (J ⊔ A : Submodule R R).map (Submodule.mkQ J) := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
      ← Submodule.map_smul_top_of_surjective A (Submodule.mkQ_surjective _),
      Ideal.smul_top_eq_self]
  rw [h, sup_comm A J]
  exact (Submodule.quotientQuotientEquivQuotient _ _ le_sup_left).length_eq

/-- If `x B ⊆ A`, then `length R/A ≤ length R/B + length R/(A + xR)`. -/
theorem length_quotient_le_add {R : Type*} [CommRing R] (x : R) (A B : Ideal R)
    (hAB : ∀ b ∈ B, x * b ∈ A) :
    Module.length R (R ⧸ A) ≤
      Module.length R (R ⧸ B) + Module.length R (R ⧸ (A ⊔ Ideal.span {x})) := by
  have hrange : LinearMap.range (LinearMap.mulLeft R x) = Ideal.span {x} := by
    ext y
    simp [Ideal.mem_span_singleton', mul_comm]
  have hexact : Function.Exact (LinearMap.mulLeft R x) (Submodule.mkQ (Ideal.span {x})) := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, hrange]
  rw [Module.length_quotient_eq_add_of_exact (Submodule.mkQ_surjective _) hexact,
    ← length_quotient_sup_eq,
    ← Submodule.map_smul_top_of_surjective A (Submodule.mkQ_surjective _), Ideal.smul_top_eq_self]
  gcongr
  exact Module.length_quotient_antitone fun b hb ↦ by simpa using hAB b hb

section Quotient

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A proper quotient of a local ring is local. -/
private lemma isLocalRing_quotient_of_ne_top {J : Ideal R} (hJ : J ≠ ⊤) : IsLocalRing (R ⧸ J) :=
  haveI := Ideal.Quotient.nontrivial_iff.mpr hJ
  IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

/-- A Hilbert–Samuel polynomial of the ring `R ⧸ J` is one of the `R`-module `R ⧸ J`. -/
private lemma IsHilbertSamuelPoly.of_quotient {J : Ideal R} [IsLocalRing (R ⧸ J)] {P : ℚ[X]}
    (h : IsHilbertSamuelPoly (maximalIdeal (R ⧸ J)) (R ⧸ J) P) :
    IsHilbertSamuelPoly (maximalIdeal R) (R ⧸ J) P := by
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk J) = maximalIdeal (R ⧸ J) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [sup_eq_left.mpr (le_maximalIdeal hJ)]
  filter_upwards [h] with n hn
  rw [hn, hilbertSamuelFunction, hilbertSamuelFunction, length_quotient_smul_top, Ideal.map_pow,
    hmap, Ideal.smul_top_eq_self]

variable [IsNoetherianRing R]

/-- The Hilbert–Samuel degree of the ring `R ⧸ J` is that of the `R`-module `R ⧸ J`. -/
private lemma hilbertSamuelDegree_quotient (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    Module.hilbertSamuelDegree (R ⧸ J) (R ⧸ J) = Module.hilbertSamuelDegree R (R ⧸ J) := by
  obtain ⟨_, _, h⟩ := exists_isHilbertSamuelPoly_binomSum
    (Ideal.IsPrime.radical inferInstance) (I := maximalIdeal (R ⧸ J)) (R ⧸ J)
  rw [Module.hilbertSamuelDegree, Module.hilbertSamuelDegree,
    h.hilbertSamuelDegree_eq (Ideal.IsPrime.radical inferInstance),
    h.of_quotient.hilbertSamuelDegree_eq (Ideal.IsPrime.radical inferInstance)]

/-- If the Hilbert–Samuel degree of `M` is at most `m`, then the Hilbert–Samuel polynomial is a
combination of the first `m + 1` binomial polynomials. -/
private lemma exists_isHilbertSamuelPoly_binomSum_of_degree_le (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] {m : ℕ}
    (h : Module.hilbertSamuelDegree R M ≤ (m : WithBot ℕ)) :
    ∃ c : ℕ → ℤ, IsHilbertSamuelPoly (maximalIdeal R) M (binomSum m c) := by
  have hm : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  obtain ⟨r, b, hb⟩ := exists_isHilbertSamuelPoly_binomSum hm M
  obtain ⟨c, hc⟩ := exists_binomSum_eq r b m (hb.hilbertSamuelDegree_eq hm ▸ h)
  exact ⟨c, hc ▸ hb⟩

/-- The Krull dimension of a Noetherian local ring is a natural number. -/
private lemma exists_nat_ringKrullDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ e : ℕ, ringKrullDim R = (e : WithBot ℕ∞) := by
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp
    (Ideal.height_ne_top (I := maximalIdeal R) (maximalIdeal.isMaximal R).ne_top)
  exact ⟨e, by rw [← maximalIdeal_height_eq_ringKrullDim, ← he]; norm_cast⟩

/-- The Hilbert–Samuel degree of a Noetherian local ring is a natural number. See also
[EGA, 0 16.2.1]. -/
private lemma exists_nat_hilbertSamuelDegree (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ k : ℕ, Module.hilbertSamuelDegree R R = (k : WithBot ℕ) := by
  have hm : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  obtain ⟨r, b, hb⟩ := exists_isHilbertSamuelPoly_binomSum hm R
  refine ⟨(binomSum r b).natDegree, ?_⟩
  rw [Module.hilbertSamuelDegree, hb.hilbertSamuelDegree_eq hm, degree_eq_natDegree]
  intro h0
  obtain ⟨n, hn⟩ := hb.exists
  have h : Module.length R (R ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R R))) = 0 := by
    have := coe_hilbertSamuelFunction hm R n
    rw [h0, eval_zero, eq_comm, Nat.cast_eq_zero] at hn
    rw [hn, Nat.cast_zero] at this
    exact this.symm
  rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff, Ideal.smul_top_eq_self] at h
  exact (maximalIdeal.isMaximal R).ne_top
    (top_le_iff.mp (h.ge.trans (Ideal.pow_le_self n.succ_ne_zero)))

/-! ### The Hilbert–Samuel degree is at most the dimension -/

/-- The Hilbert–Samuel degree of a Noetherian local ring of dimension zero is zero. -/
private lemma hilbertSamuelDegree_le_zero_of_krullDimLE_zero [Ring.KrullDimLE 0 R] :
    Module.hilbertSamuelDegree R R ≤ 0 := by
  have hm : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  have hart : IsArtinianRing R := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  obtain ⟨_, _, hb⟩ := exists_isHilbertSamuelPoly_binomSum hm R
  rw [Module.hilbertSamuelDegree, hb.hilbertSamuelDegree_eq hm, ← degree_one (R := ℚ)]
  refine degree_le_of_eventually_eval_le_add (c := (Module.length R R).toNat) ?_ one_ne_zero
    hb.leadingCoeff_nonneg
  filter_upwards [hb] with n hn
  have := ENat.toNat_le_toNat (Module.length_le_of_surjective _ (Submodule.mkQ_surjective
    (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R R)))) Module.length_ne_top
  rw [hn, eval_one, hilbertSamuelFunction]
  exact (Nat.cast_le.mpr this).trans (by linarith)

/-- If `R` is a Noetherian local ring of positive dimension, there is an element of the maximal
ideal lying in no minimal prime. -/
private lemma exists_mem_maximalIdeal_notMem_minimalPrimes (h : ¬Ring.KrullDimLE 0 R) :
    ∃ x ∈ maximalIdeal R, ∀ p ∈ minimalPrimes R, x ∉ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite
    (minimalPrimes.finite_of_isNoetherianRing R) (f := id) ⊥ ⊥ fun p hp _ _ ↦ hp.1.1).mp
      fun y hy ↦ Set.mem_iUnion₂.mpr (by simpa using hcon y hy)
  refine h (Ring.krullDimLE_zero_iff_forall_minimalPrimes_isMaximal.mpr fun q hq ↦ ?_)
  have hqm := le_maximalIdeal hq.1.1.ne_top
  have : q = maximalIdeal R := le_antisymm hqm
    (hle.trans (hp.2 ⟨hq.1.1, bot_le⟩ (hqm.trans hle)))
  exact this ▸ maximalIdeal.isMaximal R

open Pointwise in
/-- If `x` lies in no minimal prime of `R`, then `dim R/xR + 1 ≤ dim R`. -/
private lemma ringKrullDim_quotient_span_singleton_add_one_le {R : Type*}
    [CommRing R] {x : R}
    (hx : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim R := by
  have h := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (M := R) (x := x) <| by
    rwa [Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R R)]
  have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Ideal.smul_top_eq_self _
  rwa [Module.supportDim_self_eq_ringKrullDim, show Module.supportDim R (QuotSMulTop x R)
    = _ from Module.supportDim_quotient_eq_ringKrullDim (x • (⊤ : Ideal R)), heq] at h

/-- If `x ∈ 𝔪` and `d(R/xR) ≤ k`, then `d(R) ≤ k + 1`. -/
private lemma hilbertSamuelDegree_le_of_quotient_span_singleton {x : R} (hx : x ∈ maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})] {k : ℕ}
    (h : Module.hilbertSamuelDegree (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}) ≤ (k : WithBot ℕ)) :
    Module.hilbertSamuelDegree R R ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
  have hm : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  rw [hilbertSamuelDegree_quotient] at h
  obtain ⟨c, hc⟩ := exists_isHilbertSamuelPoly_binomSum_of_degree_le _ h
  obtain ⟨_, _, hb⟩ := exists_isHilbertSamuelPoly_binomSum hm R
  rw [Module.hilbertSamuelDegree, hb.hilbertSamuelDegree_eq hm]
  refine degree_le_of_eventually_eval_succ_le hb.leadingCoeff_nonneg k c ?_
  filter_upwards [hb, (tendsto_add_atTop_nat 1).eventually hb,
    (tendsto_add_atTop_nat 1).eventually hc] with n h₁ h₂ h₃
  have hle : charFn R (maximalIdeal R) R (n + 1) ≤ charFn R (maximalIdeal R) R n +
      charFn R (maximalIdeal R) (R ⧸ Ideal.span {x}) (n + 1) := by
    rw [charFn, charFn, charFn, Ideal.smul_top_eq_self, Ideal.smul_top_eq_self,
      length_quotient_sup_eq]
    exact length_quotient_le_add x _ _ fun b hb ↦ pow_succ' (maximalIdeal R) (n + 1) ▸
      Ideal.mul_mem_mul hx hb
  simp only [← coe_hilbertSamuelFunction hm] at hle
  rw [h₁, h₂, h₃]
  exact_mod_cast hle

end Quotient

/-- The Hilbert–Samuel degree is at most the dimension. -/
private lemma hilbertSamuelDegree_le_of_ringKrullDim_le (k : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      ringKrullDim R ≤ (k : WithBot ℕ∞) → Module.hilbertSamuelDegree R R ≤ (k : WithBot ℕ) := by
  induction k with
  | zero =>
    intro R _ _ _ h
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast h)
    exact hilbertSamuelDegree_le_zero_of_krullDimLE_zero
  | succ k ih =>
    intro R _ _ _ h
    by_cases h0 : Ring.KrullDimLE 0 R
    · exact hilbertSamuelDegree_le_zero_of_krullDimLE_zero.trans (Nat.cast_le.mpr (Nat.zero_le _))
    obtain ⟨x, hxm, hxnot⟩ := exists_mem_maximalIdeal_notMem_minimalPrimes h0
    have := isLocalRing_quotient_of_ne_top (J := Ideal.span {x}) <|
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hxm)
    have hdim := (ringKrullDim_quotient_span_singleton_add_one_le hxnot).trans h
    obtain ⟨j, hj⟩ := exists_nat_ringKrullDim (R ⧸ Ideal.span {x})
    refine hilbertSamuelDegree_le_of_quotient_span_singleton hxm (ih _ ?_)
    rw [hj] at hdim ⊢
    have : j + 1 ≤ k + 1 := by exact_mod_cast hdim
    exact_mod_cast Nat.le_of_succ_le_succ this

/-! ### The dimension is at most the Hilbert–Samuel degree -/

section

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- There is a prime `𝔮` with `dim R ≤ dim R/𝔮`: the smallest one of a longest chain. -/
private lemma exists_prime_ringKrullDim_le_quotient (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ q : Ideal R, q.IsPrime ∧ ringKrullDim R ≤ ringKrullDim (R ⧸ q) := by
  obtain ⟨e, he⟩ := exists_nat_ringKrullDim R
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp (he.ge : (e : WithBot ℕ∞) ≤ Order.krullDim _)
  refine ⟨l.head.asIdeal, l.head.isPrime, ?_⟩
  rw [he, ringKrullDim_quotient]
  exact Order.le_krullDim_iff.mpr
    ⟨{ length := l.length
       toFun := fun i ↦ ⟨l.toFun i, l.monotone (Fin.zero_le i)⟩
       step := fun i ↦ l.step i }, hl⟩

/-- `d(R/J) ≤ d(R)`. -/
private lemma hilbertSamuelDegree_quotient_le (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    Module.hilbertSamuelDegree (R ⧸ J) (R ⧸ J) ≤ Module.hilbertSamuelDegree R R := by
  rw [hilbertSamuelDegree_quotient]
  exact (le_max_right _ _).trans ((Ideal.max_degree_eq_degree_of_exact (maximalIdeal R)
    (Ideal.IsPrime.radical inferInstance) (f := Submodule.subtype J) (g := Submodule.mkQ J)
    (LinearMap.exact_subtype_mkQ _) Subtype.coe_injective (Submodule.mkQ_surjective _)).2.le)

/-- If `R` is a domain and `x ∈ 𝔪` is nonzero, then `d(R/xR) < d(R)`. -/
private lemma hilbertSamuelDegree_quotient_span_singleton_lt [IsDomain R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx0 : x ≠ 0) [IsLocalRing (R ⧸ Ideal.span {x})] :
    Module.hilbertSamuelDegree (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})
      < Module.hilbertSamuelDegree R R := by
  have hm : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  obtain ⟨_, _, h⟩ := exists_isHilbertSamuelPoly_binomSum hm R
  obtain ⟨_, _, h'⟩ := exists_isHilbertSamuelPoly_binomSum hm (R ⧸ Ideal.span {x})
  have hexact : Function.Exact (LinearMap.mulLeft R x) (Submodule.mkQ (Ideal.span {x})) := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
    ext y
    simp [Ideal.mem_span_singleton', mul_comm]
  have hfin : ¬IsFiniteLength R R := fun hR ↦ by
    have : Ring.KrullDimLE 0 R :=
      isArtinianRing_iff_krullDimLE_zero.mp ((isArtinianRing_iff_isFiniteLength R).mpr hR)
    have hbot : (⊥ : Ideal R) = maximalIdeal R := Ring.KrullDimLE.eq_maximalIdeal_of_isPrime ⊥
    exact hx0 (by simpa [← hbot] using hx)
  have hlt := ((Ideal.max_degree_eq_degree_of_exact (maximalIdeal R) hm hexact
    (mul_right_injective₀ hx0) (Submodule.mkQ_surjective _)).1 _ _ _
      ((isHilbertSamuelPoly_iff hm).mp h) ((isHilbertSamuelPoly_iff hm).mp h)
      ((isHilbertSamuelPoly_iff hm).mp h')).1 hfin
  rw [sub_right_comm, sub_self, zero_sub, degree_neg] at hlt
  rwa [hilbertSamuelDegree_quotient, Module.hilbertSamuelDegree, Module.hilbertSamuelDegree,
    h.hilbertSamuelDegree_eq hm, h'.hilbertSamuelDegree_eq hm]

end

/-- The dimension is at most the Hilbert–Samuel degree. -/
@[ega "0 16.2.3.2" "special case"]
private lemma ringKrullDim_le_of_hilbertSamuelDegree_le (k : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      Module.hilbertSamuelDegree R R ≤ (k : WithBot ℕ) → ringKrullDim R ≤ (k : WithBot ℕ∞) := by
  induction k using Nat.strong_induction_on with | _ k ih
  intro R _ _ _ hR
  -- Pass to a domain `S = R/𝔮` of the same dimension.
  obtain ⟨q, hq, hqle⟩ := exists_prime_ringKrullDim_le_quotient R
  have := isLocalRing_quotient_of_ne_top hq.ne_top
  have hS := (hilbertSamuelDegree_quotient_le q).trans hR
  refine hqle.trans ?_
  by_cases hfield : IsField (R ⧸ q)
  · rw [ringKrullDim_eq_zero_of_isField hfield]
    exact_mod_cast Nat.zero_le k
  -- Kill a nonzero element of its maximal ideal.
  obtain ⟨x, hxm, hx0⟩ :=
    (Submodule.ne_bot_iff _).mp (mt isField_iff_maximalIdeal_eq.mpr hfield)
  have := isLocalRing_quotient_of_ne_top (J := Ideal.span {x}) <|
    ne_top_of_le_ne_top (maximalIdeal.isMaximal (R ⧸ q)).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hxm)
  have hlt := (hilbertSamuelDegree_quotient_span_singleton_lt hxm hx0).trans_le hS
  obtain ⟨j, hj⟩ := exists_nat_hilbertSamuelDegree ((R ⧸ q) ⧸ Ideal.span {x})
  have hjk : j < k := by
    rw [hj] at hlt
    exact_mod_cast hlt
  have hreg : IsSMulRegular (R ⧸ q) x := mul_right_injective₀ hx0
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hxm]
  calc _ ≤ (j : WithBot ℕ∞) + 1 := by gcongr; exact ih j hjk _ hj.le
    _ ≤ k := by exact_mod_cast hjk

/-! ### The dimension theorem -/

/-- The Hilbert–Samuel degree of a Noetherian local ring is its Krull dimension. -/
private lemma hilbertSamuelDegree_eq_of_ringKrullDim_eq (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {e : ℕ} (he : ringKrullDim R = (e : WithBot ℕ∞)) :
    Module.hilbertSamuelDegree R R = (e : WithBot ℕ) := by
  obtain ⟨j, hj⟩ := exists_nat_hilbertSamuelDegree R
  have h₁ := ringKrullDim_le_of_hilbertSamuelDegree_le j R hj.le
  have h₂ := hilbertSamuelDegree_le_of_ringKrullDim_le e R he.le
  rw [he] at h₁
  rw [hj] at h₂ ⊢
  exact congrArg _ (le_antisymm (by exact_mod_cast h₂) (by exact_mod_cast h₁))

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The dimension of `R` is the least number of generators of an ideal of definition. -/
private lemma isLeast_spanFinrank {e : ℕ} (he : ringKrullDim R = (e : WithBot ℕ∞)) :
    IsLeast {n : ℕ | ∃ I : Ideal R, I.radical = maximalIdeal R ∧ I.spanFinrank = n} e := by
  have hheight : (maximalIdeal R).height = e := by
    rw [← maximalIdeal_height_eq_ringKrullDim] at he
    exact_mod_cast he
  have hlow (I : Ideal R) (hI : I.radical = maximalIdeal R) : e ≤ I.spanFinrank := by
    have hne : I ≠ ⊤ := fun h ↦
      (maximalIdeal.isMaximal R).ne_top (by rw [← hI, h, Ideal.radical_top])
    have h := I.height_le_spanFinrank hne
    rw [Ideal.height_eq_inf_minimalPrimes, ← Ideal.radical_minimalPrimes,
      ← Ideal.height_eq_inf_minimalPrimes, hI, hheight] at h
    exact_mod_cast h
  refine ⟨?_, fun n ⟨I, hI, hn⟩ ↦ hn ▸ hlow I hI⟩
  obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R)
  have hrad : (Ideal.span (s : Set R)).radical = maximalIdeal R := by
    rw [Ideal.radical_eq_sInf]
    exact le_antisymm (sInf_le ⟨hs.1.2, (maximalIdeal.isMaximal R).isPrime⟩)
      (le_sInf fun J hJ ↦ hs.2 ⟨hJ.2, hJ.1⟩ (le_maximalIdeal hJ.2.ne_top))
  have hle : (Ideal.span (s : Set R)).spanFinrank ≤ s.card :=
    (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans
      (Set.ncard_coe_finset s).le
  rw [hheight, Nat.cast_inj] at hcard
  exact ⟨_, hrad, le_antisymm (hle.trans hcard.le) (hlow _ hrad)⟩

/-- For large `n` the Hilbert–Samuel function of `R` is a combination
`∑_{i ≤ d} (n choose i) a i` with `a d ≠ 0` if and only if the Hilbert–Samuel degree is `d`. -/
private lemma exists_eventually_length_eq_iff (d : ℕ) :
    (∃ a : ℕ → ℤ, a d ≠ 0 ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ,
        Module.length R (R ⧸ maximalIdeal R ^ (n + 1)) = p ∧
          (p : ℤ) = ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i) ↔
      Module.hilbertSamuelDegree R R = (d : WithBot ℕ) := by
  have hm : (maximalIdeal R).radical = maximalIdeal R := Ideal.IsPrime.radical inferInstance
  have hiff (a : ℕ → ℤ) : (∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ,
      Module.length R (R ⧸ maximalIdeal R ^ (n + 1)) = p ∧
        (p : ℤ) = ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i) ↔
      IsHilbertSamuelPoly (maximalIdeal R) R (binomSum d a) := by
    rw [isHilbertSamuelPoly_iff hm]
    refine eventually_congr (.of_forall fun n ↦ exists_congr fun p ↦ ?_)
    rw [Ideal.smul_top_eq_self, binomSum_eval, eq_comm (a := (p : ℤ)),
      ← Int.cast_natCast (R := ℚ) p, Int.cast_inj]
  simp only [hiff]
  refine ⟨fun ⟨a, ha0, ha⟩ ↦ ?_, fun hd ↦ ?_⟩
  · rw [Module.hilbertSamuelDegree, ha.hilbertSamuelDegree_eq hm, binomSum_degree d a ha0]
  · obtain ⟨c, hc⟩ := exists_isHilbertSamuelPoly_binomSum_of_degree_le R hd.le
    rw [Module.hilbertSamuelDegree, hc.hilbertSamuelDegree_eq hm] at hd
    refine ⟨c, fun h0 ↦ coeff_ne_zero_of_eq_degree hd ?_, hc⟩
    rw [coeff_binomSum_self, h0, Int.cast_zero, zero_mul]

/-- For a Noetherian local ring `(R, m)` and `d : ℕ` the following are equivalent: `dim R = d`; the
function `n ↦ length_R (R / m ^ (n + 1))` is for large `n` a combination
`∑_{i ≤ d} (n choose i) * a i` with integers `a i` and `a d ≠ 0`; `d` is the least number of
generators of an ideal of definition of `R`. See also [EGA, 0 16.2.5]. -/
@[stacks 00KQ, ega "IV 5.1.6"]
theorem _root_.IsLocalRing.ringKrullDim_eq_tfae {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (d : ℕ) :
    List.TFAE
      [ringKrullDim R = d,
        ∃ a : ℕ → ℤ,
          a d ≠ 0 ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              ∃ p : ℕ,
                Module.length R (R ⧸ maximalIdeal R ^ (n + 1)) = p ∧
                  (p : ℤ) = ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i,
        IsLeast {n : ℕ | ∃ I : Ideal R, I.radical = maximalIdeal R ∧ I.spanFinrank = n} d] := by
  obtain ⟨e, he⟩ := exists_nat_ringKrullDim R
  have h₁ : ringKrullDim R = (d : WithBot ℕ∞) ↔ e = d := by
    rw [he]
    norm_cast
  have h₂ : Module.hilbertSamuelDegree R R = (d : WithBot ℕ) ↔ e = d := by
    rw [hilbertSamuelDegree_eq_of_ringKrullDim_eq R he]
    norm_cast
  tfae_have 1 ↔ 2 := by rw [h₁, exists_eventually_length_eq_iff, h₂]
  tfae_have 1 ↔ 3 := by
    rw [h₁]
    exact ⟨fun h ↦ h ▸ isLeast_spanFinrank he, fun h ↦ (isLeast_spanFinrank he).unique h⟩
  tfae_finish

end DCAG.HilbertSamuel
