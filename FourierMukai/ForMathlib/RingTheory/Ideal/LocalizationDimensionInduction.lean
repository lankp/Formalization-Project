/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.RingTheory.KrullDimension.NatCast
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Localization.Submodule

/-!
# Localization at a minimal prime and induction on the dimension

Let `R` be a Noetherian ring and let `𝔞 n J` be an ideal of `R` for every natural number `n` and
every ideal `J` of `R`.  We think of a morphism `f : R ⟶ X` in the derived category of `R` and of
the annihilators `𝔞 n J` of its tensor powers `f^{⊗ n} ⊗ R ⧸ J`.  Under formal properties of these
annihilators, some `𝔞 n I` is the unit ideal as soon as `𝔞 1 p` is not contained in `p` for every
prime `p ⊇ I`.

The argument localizes at a minimal prime of the stable value of `𝔞 n I` and then uses induction on
the dimension: from the reduced quotients of dimension at most `d` to all quotients of dimension at
most `d`, and from these to the reduced quotients of dimension at most `d + 1`, by dividing by a
regular element.

## Main results

* `Ideal.exists_mem_mk_mem_nonZeroDivisors`: an ideal that contains a power of the maximal ideal
  contains a regular element of a reduced quotient that is not the residue field.
* `Ideal.exists_eq_top_of_forall_prime`: the induction.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Theorem 1.1.
-/

public section

open IsLocalRing

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Let `S` be a Noetherian local ring and `𝔟` a radical ideal other than the maximal ideal.  An
ideal `𝔠` of `R` whose extension to `S` contains a power of the maximal ideal contains an element
that is regular in `S ⧸ 𝔟`. -/
theorem exists_mem_mk_mem_nonZeroDivisors [IsLocalRing S] [IsNoetherianRing S] (φ : R →+* S)
    {𝔟 : Ideal S} (hr : 𝔟.IsRadical) (hb : 𝔟 ≠ maximalIdeal S) {𝔠 : Ideal R} {m : ℕ}
    (hm : maximalIdeal S ^ m ≤ 𝔠.map φ) :
    ∃ x ∈ 𝔠, Ideal.Quotient.mk 𝔟 (φ x) ∈ nonZeroDivisors (S ⧸ 𝔟) := by
  by_contra h
  push Not at h
  let ψ : R →+* S ⧸ 𝔟 := (Ideal.Quotient.mk 𝔟).comp φ
  have hsub : (𝔠 : Set R) ⊆ ⋃ q ∈ associatedPrimes (S ⧸ 𝔟) (S ⧸ 𝔟), q.comap ψ := by
    intro x hx
    have hx' : ψ x ∈ ⋃ q ∈ associatedPrimes (S ⧸ 𝔟) (S ⧸ 𝔟), (q : Set (S ⧸ 𝔟)) := by
      rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
      exact h x hx
    simpa using hx'
  obtain ⟨q, hq, hle⟩ := (𝔠.subset_union_prime_finite (associatedPrimes.finite _ _) ⊤ ⊤
    fun q hq _ _ ↦ have := hq.1; Ideal.comap_isPrime ψ q).1 hsub
  have hqp : q.IsPrime := hq.1
  have hmax : maximalIdeal S ≤ q.comap (Ideal.Quotient.mk 𝔟) := by
    have := Ideal.comap_isPrime (Ideal.Quotient.mk 𝔟) q
    exact this.le_of_pow_le (hm.trans (Ideal.map_le_iff_le_comap.2 hle))
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hq
  obtain ⟨-, y, hy⟩ := hq
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have key : ∀ z : S, z * y ∈ 𝔟 ↔ Ideal.Quotient.mk 𝔟 z ∈ q := fun z ↦ by
    rw [hy, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul, Submodule.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem]
  have hyb : y ∉ 𝔟 := fun hyb ↦ hqp.ne_top ((Ideal.eq_top_iff_one q).2
    (by simpa using (key 1).1 (by simpa using hyb)))
  have hu : IsUnit y := by
    by_contra hu
    exact hyb (hr ⟨2, by simpa [pow_two] using (key y).2 (hmax ((mem_maximalIdeal y).2 hu))⟩)
  refine hb (le_antisymm (le_maximalIdeal fun ht ↦ hyb (ht ▸ Submodule.mem_top)) fun z hz ↦ ?_)
  exact (Ideal.mul_unit_mem_iff_mem 𝔟 hu).1 ((key z).2 (hmax hz))

/-- An ideal of a Noetherian ring that is contained in the contraction of the extension of `J` to a
localization is multiplied into `J` by an element of the multiplicative set. -/
theorem exists_forall_mul_mem_of_le_comap_map [Algebra R S] [IsNoetherianRing R] (M : Submonoid R)
    [IsLocalization M S] {J K : Ideal R}
    (h : K ≤ (J.map (algebraMap R S)).comap (algebraMap R S)) :
    ∃ s ∈ M, ∀ y ∈ K, s * y ∈ J := by
  have h₁ : ∀ y ∈ K, ∃ s ∈ M, s * y ∈ J := fun y hy ↦
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M S J y).1 (h hy)
  obtain ⟨t, rfl⟩ := IsNoetherian.noetherian K
  choose! s hs hsJ using h₁
  refine ⟨∏ y ∈ t, s y, M.prod_mem fun y hy ↦ hs y (Submodule.subset_span hy),
    fun y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hy
    rw [hc, mul_right_comm]
    exact J.mul_mem_right _ (hsJ y (Submodule.subset_span hy))
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact J.add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ hy

/-! ### The dimension of a quotient -/

/-- If `x` is regular in `S ⧸ 𝔟`, then the dimension of `S ⧸ (𝔟 + (x))` is at most that of `S ⧸ 𝔟`
minus one.  AxiomMath has this statement in
`StacksFrontier/AlgebraicGeometry/FormalGeometry/VarbaroConnectedness.lean`, which a module on
Mathlib alone does not import. -/
private theorem ringKrullDim_quotient_sup_span_singleton_add_one_le {𝔟 : Ideal S} {x : S}
    (hx : Ideal.Quotient.mk 𝔟 x ∈ nonZeroDivisors (S ⧸ 𝔟)) :
    ringKrullDim (S ⧸ 𝔟 ⊔ Ideal.span {x}) + 1 ≤ ringKrullDim (S ⧸ 𝔟) := by
  refine le_trans (le_of_eq ?_) (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx)
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _), Ideal.map_span,
    Set.image_singleton]

private theorem map_comap_sup_span_singleton [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (𝔟 : Ideal S) (x : R) :
    (𝔟.comap (algebraMap R S) ⊔ Ideal.span {x}).map (algebraMap R S) =
      𝔟 ⊔ Ideal.span {algebraMap R S x} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← Ideal.under_def,
    IsLocalization.map_under M S]

private theorem eq_top_of_ringKrullDim_quotient_add_one_le_zero {𝔟 : Ideal S}
    (h : ringKrullDim (S ⧸ 𝔟) + 1 ≤ 0) : 𝔟 = ⊤ := by
  refine Ideal.Quotient.subsingleton_iff.1 ?_
  by_contra h'
  rw [not_subsingleton_iff_nontrivial] at h'
  have := (add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := S ⧸ 𝔟)) 1).trans h
  norm_num at this

private theorem exists_nat_ringKrullDim_quotient_le [IsLocalRing S] [IsNoetherianRing S]
    (𝔟 : Ideal S) : ∃ d : ℕ, ringKrullDim (S ⧸ 𝔟) ≤ d :=
  (exists_natCast_eq_ringKrullDim S).imp fun _ hd ↦ (ringKrullDim_quotient_le _).trans hd.le

/-- If $sI\subseteq J$ implies $s\mathfrak a_n(I)\subseteq\mathfrak a_n(J)$, then
$\mathfrak a_n$ is monotone. -/
private theorem le_of_forall_mul_mem {𝔞 : ℕ → Ideal R → Ideal R}
    (hsmul : ∀ n I J, ∀ s : R, (∀ y ∈ I, s * y ∈ J) → ∀ r ∈ 𝔞 n I, s * r ∈ 𝔞 n J) (n : ℕ)
    {I J : Ideal R} (h : I ≤ J) : 𝔞 n I ≤ 𝔞 n J := fun r hr ↦ by
  simpa using hsmul n I J 1 (fun y hy ↦ by simpa using h hy) r hr

section Annihilators

variable {𝔞 : ℕ → Ideal R → Ideal R}

/-- If `𝔞 a I * 𝔞 b J ≤ 𝔞 (a + b) (I * J)`, then `𝔞 a I ^ r ≤ 𝔞 (r * a) (I ^ r)`. -/
theorem pow_le_of_mul_le (hmul : ∀ a b I J, 𝔞 a I * 𝔞 b J ≤ 𝔞 (a + b) (I * J))
    (hle : ∀ n J, J ≤ 𝔞 n J) (a : ℕ) (I : Ideal R) (r : ℕ) : 𝔞 a I ^ r ≤ 𝔞 (r * a) (I ^ r) := by
  induction r with
  | zero => simpa using hle 0 ⊤
  | succ r ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left ih).trans (hmul _ _ _ _)

variable [IsNoetherianRing R]
  (hmul : ∀ a b I J, 𝔞 a I * 𝔞 b J ≤ 𝔞 (a + b) (I * J))
  (hle : ∀ n J, J ≤ 𝔞 n J)
  (hsmul : ∀ n I J, ∀ s : R, (∀ y ∈ I, s * y ∈ J) → ∀ r ∈ 𝔞 n I, s * r ∈ 𝔞 n J)
  (hreg : ∀ a b J, ∀ x ∈ 𝔞 a J, Ideal.Quotient.mk J x ∈ nonZeroDivisors (R ⧸ J) →
    𝔞 b (J ⊔ Ideal.span {x}) ≤ 𝔞 (a + b) J)

include hmul hle hsmul in
/-- The step from reduced quotients to all quotients: if `𝔞 a √J` is not contained in the prime
`p`, then neither is some `𝔞 n J`. -/
theorem exists_not_le_of_radical {p J : Ideal R} [p.IsPrime] {a : ℕ} (h : ¬ 𝔞 a J.radical ≤ p) :
    ∃ n, ¬ 𝔞 n J ≤ p := by
  obtain ⟨r, hr⟩ := J.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨r * a, fun hJ ↦ h ?_⟩
  refine Ideal.IsPrime.le_of_pow_le (n := r) ((pow_le_of_mul_le hmul hle a _ r).trans fun x hx ↦ ?_)
  exact hJ (by simpa using hsmul _ _ J 1 (fun y hy ↦ by simpa using hr hy) x hx)

variable (p : Ideal R) [p.IsPrime] [Algebra R S] [IsLocalization.AtPrime S p]
  (hp : ¬ 𝔞 1 p ≤ p)

include hmul hle hsmul hreg hp in
/-- **The induction on the dimension.**  Let `S` be the localization of `R` at `p`, let `𝔟` be an
ideal of `S` with contraction `J`, and suppose that the extension to `S` of some `𝔞 k J` contains a
power of the maximal ideal.  Then some `𝔞 n J` is not contained in `p`. -/
theorem exists_not_le_comap [IsLocalRing S] [IsNoetherianRing S] (d : ℕ) (𝔟 : Ideal S)
    (hd : ringKrullDim (S ⧸ 𝔟) ≤ d) {k m : ℕ}
    (hm : maximalIdeal S ^ m ≤ (𝔞 k (𝔟.comap (algebraMap R S))).map (algebraMap R S)) :
    ∃ n, ¬ 𝔞 n (𝔟.comap (algebraMap R S)) ≤ p := by
  have hmono (n I J) (h : I ≤ J) : 𝔞 n I ≤ 𝔞 n J := le_of_forall_mul_mem hsmul n h
  induction d using Nat.strong_induction_on generalizing 𝔟 k m with
  | _ d ih =>
  suffices hF : ∃ n, ¬ 𝔞 n (𝔟.radical.comap (algebraMap R S)) ≤ p by
    obtain ⟨n, hn⟩ := hF
    exact exists_not_le_of_radical hmul hle hsmul (a := n) (by rwa [← Ideal.comap_radical])
  by_cases hb : 𝔟.radical = maximalIdeal S
  · exact ⟨1, by rwa [hb, ← Ideal.under_def, IsLocalization.AtPrime.under_maximalIdeal S p]⟩
  have hm' := hm.trans (Ideal.map_mono (hmono k _ _ (Ideal.comap_mono 𝔟.le_radical)))
  obtain ⟨x, hx, hxr⟩ := exists_mem_mk_mem_nonZeroDivisors _ 𝔟.radical_isRadical hb hm'
  set J := 𝔟.radical.comap (algebraMap R S) with hJ
  have hdim := (ringKrullDim_quotient_sup_span_singleton_add_one_le hxr).trans
    ((ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective 𝔟.le_radical)).trans hd)
  obtain ⟨n, hn⟩ : ∃ n, ¬ 𝔞 n ((𝔟.radical ⊔ Ideal.span {algebraMap R S x}).comap
      (algebraMap R S)) ≤ p := by
    have hm'' := hm'.trans (Ideal.map_mono (hmono k _ _ (Ideal.comap_mono (le_sup_left
      (b := Ideal.span {algebraMap R S x})))))
    obtain _ | d := d
    · have htop := eq_top_of_ringKrullDim_quotient_add_one_le_zero (by simpa using hdim)
      exact ⟨0, fun h ↦ ‹p.IsPrime›.ne_top
        (top_le_iff.1 ((hle 0 ⊤).trans (by rwa [htop, Ideal.comap_top] at h)))⟩
    · exact ih d d.lt_succ_self _ (ENat.WithBot.add_le_add_one_right_iff.1 (by simpa using hdim))
        hm''
  obtain ⟨s, hs, hsJ⟩ := exists_forall_mul_mem_of_le_comap_map (S := S) p.primeCompl
    (J := J ⊔ Ideal.span {x}) (Ideal.comap_mono (map_comap_sup_span_singleton p.primeCompl _ x).ge)
  refine ⟨k + n, fun hlt ↦ hn fun r hr ↦ ?_⟩
  have hxJ : Ideal.Quotient.mk J x ∈ nonZeroDivisors (R ⧸ J) :=
    mem_nonZeroDivisors_of_injective (Ideal.quotientMap_injective (I := 𝔟.radical)
      (f := algebraMap R S)) hxr
  exact ((‹p.IsPrime›.mem_or_mem (hlt (hreg k n J x hx hxJ (hsmul n _ _ s hsJ r hr)))).resolve_left
    hs)

omit [Algebra R S] [IsLocalization.AtPrime S p] in
include hmul hle hsmul hreg in
/-- **Localization at a minimal prime and induction on the dimension.**  Let `R` be a Noetherian
ring with ideals `𝔞 n J`, increasing in `n`, such that `J ≤ 𝔞 n J`, such that `s I ≤ J` implies
`s 𝔞 n I ≤ 𝔞 n J`, such that `𝔞 a I * 𝔞 b J ≤ 𝔞 (a + b) (I * J)`, and such that
`𝔞 b (J + (x)) ≤ 𝔞 (a + b) J` for every `x ∈ 𝔞 a J` that is regular in `R ⧸ J`.  If `𝔞 1 p` is not
contained in `p` for every prime `p ⊇ I`, then `𝔞 n I = R` for some `n`. -/
theorem exists_eq_top_of_forall_prime (hsucc : ∀ n J, 𝔞 n J ≤ 𝔞 (n + 1) J) (I : Ideal R)
    (hp : ∀ p : Ideal R, p.IsPrime → I ≤ p → ¬ 𝔞 1 p ≤ p) : ∃ n, 𝔞 n I = ⊤ := by
  have hmono : Monotone fun n ↦ 𝔞 n I := monotone_nat_of_le_succ fun n ↦ hsucc n I
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)
    ⟨fun n ↦ 𝔞 n I, hmono⟩
  refine ⟨n, ?_⟩
  by_contra htop
  obtain ⟨p, hpmin⟩ := Ideal.nonempty_minimalPrimes htop
  have hpp := hpmin.isPrime
  let S := Localization.AtPrime p
  have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := S) p _ hpmin
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal p S] at hrad
  obtain ⟨m, hm⟩ := ((𝔞 n I).map (algebraMap R S)).exists_radical_pow_le_of_fg
    (IsNoetherian.noetherian _)
  rw [hrad] at hm
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_quotient_le (I.map (algebraMap R S))
  have hIJ : ∀ y ∈ I, 1 * y ∈ (I.map (algebraMap R S)).comap (algebraMap R S) := fun y hy ↦ by
    simpa using Ideal.mem_map_of_mem _ hy
  obtain ⟨N, hN⟩ := exists_not_le_comap (S := S) hmul hle hsmul hreg p
    (hp p hpp ((hle n I).trans hpmin.le)) d (I.map (algebraMap R S)) hd (k := n)
    (hm.trans (Ideal.map_mono fun r hr ↦ by simpa using hsmul n _ _ 1 hIJ r hr))
  obtain ⟨s, hs, hsI⟩ := exists_forall_mul_mem_of_le_comap_map (S := S) p.primeCompl (J := I) le_rfl
  refine hN fun r hr ↦ (hpp.mem_or_mem (x := s) ?_).resolve_left hs
  refine hpmin.le ?_
  rw [show 𝔞 n I = 𝔞 (max n N) I from hn _ (le_max_left _ _)]
  exact hmono (le_max_right _ _) (hsmul N _ _ s hsI r hr)

end Annihilators

end Ideal
