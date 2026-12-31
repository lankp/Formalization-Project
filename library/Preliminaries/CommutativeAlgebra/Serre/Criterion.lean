/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Serre/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.IntegralClosure.Pi
public import Preliminaries.CommutativeAlgebra.LocalRing.FiniteModification

/-!
# Serre's criterion for normality

## Main results

* `isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth`: a
  Noetherian ring is normal if and only if it satisfies `(R_1)` and `(S_2)`.

## References

* [Stacks Project, Tag 031S](https://stacks.math.columbia.edu/tag/031S)
* [EGA IV, Theorem 5.8.6]
-/

@[expose] public section

universe u

namespace DCAG.Serre.NormalityCriterion

open IsLocalRing RingTheory.Sequence Polynomial

/-! ### Generalities -/

/-- In a domain the zero ideal is a minimal prime. -/
private lemma bot_mem_minimalPrimes (S : Type u) [CommRing S] [IsDomain S] :
    (⊥ : Ideal S) ∈ minimalPrimes S :=
  ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ ↦ bot_le⟩

/-- A local domain whose maximal ideal vanishes is zero-dimensional. -/
private lemma ringKrullDim_eq_zero_of_maximalIdeal_eq_bot (S : Type u) [CommRing S] [IsDomain S]
    [IsLocalRing S] (h : maximalIdeal S = ⊥) : ringKrullDim S = 0 := by
  have hh : (maximalIdeal S).height = 0 :=
    Ideal.height_eq_zero_iff.2 (h ▸ bot_mem_minimalPrimes S)
  have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
  rw [hh] at this
  simpa using this.symm

/-- A Noetherian local domain with nonzero maximal ideal has positive depth. -/
private lemma one_le_depth_of_maximalIdeal_ne_bot (S : Type u) [CommRing S]
    [IsLocalRing S] [IsDomain S] (h : maximalIdeal S ≠ ⊥) :
    1 ≤ Module.depth S (maximalIdeal S) S := by
  obtain ⟨x, hxm, hx0⟩ : ∃ x ∈ maximalIdeal S, x ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact h (le_antisymm (fun a ha ↦ (Submodule.mem_bot S).2 (hcon a ha)) bot_le)
  have hxreg : IsSMulRegular S x := by
    simpa [IsSMulRegular, Function.Injective] using
      fun a b (hab : x * a = x * b) ↦ mul_left_cancel₀ hx0 hab
  have : Nontrivial (QuotSMulTop x S) := nontrivial_quotSMulTop_of_mem_maximalIdeal S hxm
  have hreg : IsRegular S [x] := (isRegular_cons_iff S x []).2 ⟨hxreg, IsRegular.nil S _⟩
  simpa using Module.le_depth_of_isRegular (maximalIdeal S) (M := S) (rs := [x])
    (by simpa using hxm) hreg

/-- The inequality `min {2, a} ≤ b` in `ℕ∞` from its two nontrivial instances. -/
private lemma min_two_le_of_forall {a b : ℕ∞} (h1 : 1 ≤ a → 1 ≤ b) (h2 : 2 ≤ a → 2 ≤ b) :
    min 2 a ≤ b := by
  rcases le_or_gt 2 a with hc | hc
  · rw [min_eq_left hc]
    exact h2 hc
  · rw [min_eq_right hc.le]
    rcases eq_or_ne a 0 with rfl | h0
    · exact zero_le
    · have ha1 : a = 1 := le_antisymm (ENat.lt_two_iff.1 hc) (Order.one_le_iff_ne_zero.2 h0)
      rw [ha1]
      exact h1 ha1.ge

/-- Assembling the two nontrivial cases of the inequality `min {2, dim R} ≤ depth R`. -/
private lemma min_two_le_depth (S : Type u) [CommRing S] [IsLocalRing S]
    (h1 : 1 ≤ ringKrullDim S → 1 ≤ Module.depth S (maximalIdeal S) S)
    (h2 : 2 ≤ ringKrullDim S → 2 ≤ Module.depth S (maximalIdeal S) S) :
    min 2 (ringKrullDim S) ≤ (Module.depth S (maximalIdeal S) S : WithBot ℕ∞) := by
  have hh : (((maximalIdeal S).height : ℕ∞) : WithBot ℕ∞) = ringKrullDim S :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
  have hmin : min (2 : WithBot ℕ∞) (((maximalIdeal S).height : ℕ∞) : WithBot ℕ∞)
      = ((min 2 (maximalIdeal S).height : ℕ∞) : WithBot ℕ∞) := by norm_cast
  rw [← hh, hmin]
  refine WithBot.coe_le_coe.2 (min_two_le_of_forall (fun hc ↦ h1 ?_) (fun hc ↦ h2 ?_))
  · rw [← hh]
    exact WithBot.coe_le_coe.2 hc
  · rw [← hh, show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl]
    exact WithBot.coe_le_coe.2 hc

/-! ### Ruling out a small finite extension over a normal domain -/

/-- Let `S ⊆ S'` be a finite extension of an integrally closed domain. If `x S' ⊆ S` for some
nonzero `x ∈ S` that is a nonzerodivisor on `S'`, then `S = S'`. -/
private lemma surjective_algebraMap_of_isIntegrallyClosed {S : Type u} [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] {S' : Type u} [CommRing S'] [Algebra S S'] [Module.Finite S S']
    (hinj : Function.Injective (algebraMap S S')) {x : S} (hx : x ≠ 0)
    (hxreg : IsSMulRegular S' x)
    (hcond : ∀ y : S', ∃ a : S, algebraMap S S' a = algebraMap S S' x * y) :
    Function.Surjective (algebraMap S S') := by
  have : Algebra.IsIntegral S S' := Algebra.IsIntegral.of_finite S S'
  intro y
  obtain ⟨a, ha⟩ := hcond y
  obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := S) y
  have key : Polynomial.eval a (p.scaleRoots x) = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply (algebraMap S S') a, ha,
      Polynomial.scaleRoots_eval₂_mul, hpe, mul_zero]
  have hinjK : Function.Injective (algebraMap S (FractionRing S)) :=
    IsFractionRing.injective S (FractionRing S)
  have hxK : algebraMap S (FractionRing S) x ≠ 0 := fun h ↦
    hx (hinjK (by simpa using h))
  set k : FractionRing S := algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) x
    with hkdef
  have hk : algebraMap S (FractionRing S) x * k = algebraMap S (FractionRing S) a := by
    rw [hkdef, mul_div_cancel₀ _ hxK]
  have hint : IsIntegral S k := by
    refine ⟨p, hpm, ?_⟩
    have h1 : Polynomial.eval₂ (algebraMap S (FractionRing S))
        (algebraMap S (FractionRing S) x * k) (p.scaleRoots x) = 0 := by
      rw [hk, Polynomial.eval₂_at_apply, key, map_zero]
    rw [Polynomial.scaleRoots_eval₂_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (pow_ne_zero _ hxK)
    · exact h
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hab : x * b = a := hinjK (by rw [map_mul, hb, hk])
  refine ⟨b, hxreg ?_⟩
  change x • algebraMap S S' b = x • y
  rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, hab, ha]

/-- If a power of the maximal ideal of a local domain that is not a field kills the kernel of
`S → S'`, then `S → S'` is injective. -/
private theorem injective_algebraMap_of_pow_mul_ker_eq_bot (S : Type u) [CommRing S]
    [IsLocalRing S] [IsDomain S]
    (hmne : maximalIdeal S ≠ ⊥) (S' : Type u) [CommRing S'] [Algebra S S'] (n : ℕ)
    (hker : maximalIdeal S ^ n * RingHom.ker (algebraMap S S') = ⊥) :
    Function.Injective (algebraMap S S') := by
  rcases Submodule.mul_eq_bot.1 hker with h | h
  · exact absurd (le_antisymm (fun a ha ↦ IsReduced.eq_zero a
      ⟨n, (Submodule.mem_bot S).1 (h ▸ Ideal.pow_mem_pow ha n)⟩) bot_le) hmne
  · rw [RingHom.injective_iff_ker_eq_bot]
    exact h

/-- Case (4) of Lemma 0BHZ is excluded for a normal domain `S` that is not a field: `S → S'` is
injective, and `S'` lies in the fraction field of `S`. -/
private lemma not_exists_finite_of_isIntegrallyClosed (S : Type u) [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] [IsDomain S] [IsIntegrallyClosed S]
    (hmne : maximalIdeal S ≠ ⊥) (S' : Type u) [CommRing S'] [Algebra S S'] [Nontrivial S']
    [Module.Finite S S'] (hnbij : ¬ Function.Bijective (algebraMap S S'))
    (hass : maximalIdeal S ∉ associatedPrimes S S') (n : ℕ)
    (hker : maximalIdeal S ^ n * RingHom.ker (algebraMap S S') = ⊥)
    (hcok : maximalIdeal S ^ n • (⊤ : Submodule S S') ≤
      LinearMap.range (Algebra.linearMap S S')) : False := by
  have hinj := injective_algebraMap_of_pow_mul_ker_eq_bot S hmne S' n hker
  obtain ⟨x, hxm, hxreg⟩ : ∃ x ∈ maximalIdeal S, IsSMulRegular S' x :=
    (Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le (maximalIdeal S) S'
      (associatedPrimes.finite S S')).2 fun _ hq hle ↦
        hass (((maximalIdeal.isMaximal S).eq_of_le hq.1.ne_top hle) ▸ hq)
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := exists_ne (0 : S')
    exact hc (hxreg (by simp))
  refine hnbij ⟨hinj, surjective_algebraMap_of_isIntegrallyClosed hinj (pow_ne_zero n hx0)
    (hxreg.pow n) fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := hcok (Submodule.smul_mem_smul (Ideal.pow_mem_pow hxm n) Submodule.mem_top)
  exact ⟨a, by simpa [Algebra.smul_def] using ha⟩

/-- A Noetherian local integrally closed domain of dimension at least `2` has depth at least
`2`: cases (1), (2) and (4) of Lemma 0BHZ are excluded. See also [EGA, IV 5.8.6],
[SGA, 2 XI 3.11]. -/
private lemma two_le_depth_of_isIntegrallyClosed (S : Type u) [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [IsDomain S] [IsIntegrallyClosed S] (hdim : 2 ≤ ringKrullDim S) :
    2 ≤ Module.depth S (maximalIdeal S) S := by
  obtain ⟨i, hi, -⟩ :=
    IsLocalRing.existsUnique_isArtinianRing_or_regular_or_two_le_depth_or_exists_finite S
  have hmne : maximalIdeal S ≠ ⊥ := by
    intro h
    rw [ringKrullDim_eq_zero_of_maximalIdeal_eq_bot S h] at hdim
    norm_num at hdim
  fin_cases i
  · -- `S` is Artinian, hence zero-dimensional.
    have : Ring.KrullDimLE 0 S := (isArtinianRing_iff_krullDimLE_zero).1 hi
    rw [Ring.krullDimLE_iff] at this
    exact absurd (hdim.trans (by simpa using this)) (by simp)
  · -- `S` is regular of dimension `1`.
    rw [hi.2] at hdim
    simp at hdim
  · simpa using hi
  · obtain ⟨S', _, _, _, _, hnbij, hass, n, hker, hcok⟩ := hi
    exact (not_exists_finite_of_isIntegrallyClosed S hmne S' hnbij hass n hker hcok).elim

/-! ### Normal implies `(R_1)` and `(S_2)` -/

/-- The local ring at a prime of height at most `1` has dimension `0` or `1`. -/
private lemma ringKrullDim_atPrime_eq_zero_or_one {R : Type u} [CommRing R] (p : Ideal R)
    [p.IsPrime] (hp : p.height ≤ 1) :
    ringKrullDim (Localization.AtPrime p) = 0 ∨ ringKrullDim (Localization.AtPrime p) = 1 := by
  have hdim : ringKrullDim (Localization.AtPrime p) = (p.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p _
  rcases eq_or_ne p.height 0 with h0 | h0
  · exact .inl (by rw [hdim, h0]; rfl)
  · exact .inr (by rw [hdim, le_antisymm hp (Order.one_le_iff_ne_zero.2 h0)]; rfl)

private lemma isRegularLocalRing_of_height_le_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    [IsIntegrallyClosed (Localization.AtPrime p)] (hp : p.height ≤ 1) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  rcases ringKrullDim_atPrime_eq_zero_or_one p hp with hd0 | hd1
  · exact .of_isReduced_of_ringKrullDim_eq_zero _ hd0
  · have h5 : IsNoetherianRing (Localization.AtPrime p) ∧ IsLocalRing (Localization.AtPrime p) ∧
        IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) ∧
        ringKrullDim (Localization.AtPrime p) = 1 :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, hd1⟩
    have hiff := (isDiscreteValuationRing_tfae (Localization.AtPrime p)).out 5 3
    exact (hiff.1 h5).1

/-- A normal Noetherian ring satisfies `(R_1)` and `(S_2)`. See also [SGA, 2 XI 3.11]. -/
private lemma isRegularLocalRing_and_min_le_depth_of_isIntegrallyClosed {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    (∀ (p : Ideal R) [p.IsPrime], p.height ≤ 1 →
        IsRegularLocalRing (Localization.AtPrime p)) ∧
      ∀ (p : Ideal R) [p.IsPrime],
        min 2 (ringKrullDim (Localization.AtPrime p)) ≤
          (Module.depth (Localization.AtPrime p)
            (IsLocalRing.maximalIdeal (Localization.AtPrime p))
            (Localization.AtPrime p) : WithBot ℕ∞) := by
  refine ⟨fun p _ hp ↦ ?_, fun p _ ↦ ?_⟩
  · obtain ⟨hd, hi⟩ := h p
    exact isRegularLocalRing_of_height_le_one p hp
  · obtain ⟨hd, hi⟩ := h p
    refine min_two_le_depth _ (fun h1 ↦ ?_) (fun h2 ↦ ?_)
    · refine one_le_depth_of_maximalIdeal_ne_bot _ fun hb ↦ ?_
      rw [ringKrullDim_eq_zero_of_maximalIdeal_eq_bot _ hb] at h1
      norm_num at h1
    · exact two_le_depth_of_isIntegrallyClosed _ h2

/-! ### Regular local rings of dimension at most one -/

/-- A field is a normal domain. -/
private lemma isDomain_and_isIntegrallyClosed_of_isField (S : Type u) [CommRing S]
    (h : IsField S) : IsDomain S ∧ IsIntegrallyClosed S := by
  let _i : Field S := h.toField
  exact ⟨inferInstance, inferInstance⟩

/-- Property `(R_1)` already gives normality at a prime of height at most `1`: the local ring is
a field when the height is `0` and a discrete valuation ring by Lemma 00PD when it is `1`. -/
private lemma normal_atPrime_of_height_le_one {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (h : IsRegularLocalRing (Localization.AtPrime p))
    (hp : p.height ≤ 1) :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  rcases ringKrullDim_atPrime_eq_zero_or_one p hp with hd0 | hd1
  · exact isDomain_and_isIntegrallyClosed_of_isField _
      (IsRegularLocalRing.isField_of_ringKrullDim_eq_zero _ hd0)
  · have hiff := (isDiscreteValuationRing_tfae (Localization.AtPrime p)).out 3 1
    obtain ⟨hdom, hdvr⟩ := hiff.1 ⟨h, hd1⟩
    exact ⟨hdom, inferInstance⟩

/-! ### Reducedness from reducedness away from the closed point -/

/-- The maximal ideal lies in the radical of an ideal contained in no other prime. -/
private lemma maximalIdeal_le_radical_of_forall_not_le {S : Type u} [CommRing S] [IsLocalRing S]
    (I : Ideal S) (h : ∀ q : Ideal S, q.IsPrime → q ≠ maximalIdeal S → ¬ I ≤ q) :
    maximalIdeal S ≤ I.radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨hIq, hq⟩
  by_cases hqm : q = maximalIdeal S
  · exact hqm ▸ le_rfl
  · exact (h q hq hqm hIq).elim

/-- A Noetherian local ring is reduced if its localizations at the other primes are reduced and the
maximal ideal contains a nonzerodivisor. -/
private lemma isReduced_of_forall_isReduced_localization (S : Type u) [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S]
    (ht : ∃ t ∈ maximalIdeal S, t ∈ nonZeroDivisors S)
    (h : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S →
      IsReduced (Localization.AtPrime q)) :
    IsReduced S := by
  refine ⟨fun a ha ↦ ?_⟩
  by_contra hne
  set I : Ideal S := (Submodule.span S {a}).annihilator with hI
  have hmle : maximalIdeal S ≤ I.radical := by
    refine maximalIdeal_le_radical_of_forall_not_le I fun q hq hqm hIq ↦ ?_
    have hred := h q hq hqm
    have h0 : algebraMap S (Localization.AtPrime q) a = 0 :=
      IsReduced.eq_zero _ (ha.map _)
    rw [IsLocalization.map_eq_zero_iff q.primeCompl] at h0
    obtain ⟨⟨s, hs⟩, hsa⟩ := h0
    refine hs (hIq ?_)
    rw [hI, Submodule.mem_annihilator_span_singleton]
    simpa [smul_eq_mul] using hsa
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmle (IsNoetherian.noetherian _)
  obtain ⟨t, htm, ht'⟩ := ht
  have hta : a * t ^ n = 0 := by
    have hmem : t ^ n ∈ I := hn (Ideal.pow_mem_pow htm n)
    rw [hI, Submodule.mem_annihilator_span_singleton] at hmem
    simpa [smul_eq_mul, mul_comm] using hmem
  exact hne ((mem_nonZeroDivisors_iff.1 (pow_mem ht' n)).2 a hta)

/-- A positive depth produces a nonzerodivisor in the maximal ideal. -/
private lemma exists_mem_nonZeroDivisors_of_one_le_depth (S : Type u) [CommRing S]
    [IsLocalRing S] (h : 1 ≤ Module.depth S (maximalIdeal S) S) :
    ∃ t ∈ maximalIdeal S, t ∈ nonZeroDivisors S := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  rw [Module.depth] at h
  split at h
  · rename_i hm
    exact (maximalIdeal.isMaximal S).ne_top (by simpa using hm)
  · refine absurd h (not_le.2 (lt_of_le_of_lt (b := (0 : ℕ∞))
      (iSup₂_le fun rs hrs ↦ ?_) zero_lt_one))
    rcases rs with _ | ⟨t, ts⟩
    · simp
    · exfalso
      obtain ⟨hmem, hreg⟩ := hrs
      have ht : IsSMulRegular S t := ((isRegular_cons_iff S t ts).1 hreg).1
      refine hcon t (hmem t (by simp)) (mem_nonZeroDivisors_iff.2 ⟨?_, ?_⟩)
      · intro x hx
        exact ht (by simpa [smul_eq_mul] using hx)
      · intro x hx
        exact ht (by simpa [smul_eq_mul, mul_comm] using hx)

/-! ### Bookkeeping in `ℕ∞` -/

/-- In `ℕ∞`, an element not below `1` is at least `2`. -/
private lemma two_le_of_not_le_one {a : ℕ∞} (h : ¬ a ≤ 1) : 2 ≤ a :=
  not_lt.1 fun hlt ↦ h (ENat.lt_two_iff.1 hlt)

/-- Reading `(S_2)` at a prime of dimension at least `2` as `2 ≤ depth`. -/
private lemma two_le_depth_of_min_le (S : Type u) [CommRing S] [IsLocalRing S]
    (h : min 2 (ringKrullDim S) ≤ (Module.depth S (maximalIdeal S) S : WithBot ℕ∞))
    (hd : 2 ≤ ringKrullDim S) : 2 ≤ Module.depth S (maximalIdeal S) S := by
  rw [min_eq_left hd, show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl] at h
  exact WithBot.coe_le_coe.1 h

/-! ### `(R_1)` and `(S_2)` imply normal -/

/-- Case (4) of Lemma 0BHZ is excluded by depth at least `2`, by the uniqueness in that lemma. -/
private lemma not_exists_finite_of_two_le_depth (S : Type u) [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] (hdep : 2 ≤ Module.depth S (maximalIdeal S) S)
    (S' : Type u) [CommRing S'] [Algebra S S'] (hnt : Nontrivial S') (hfin : Module.Finite S S')
    (hnbij : ¬ Function.Bijective (algebraMap S S'))
    (hass : maximalIdeal S ∉ associatedPrimes S S') (n : ℕ)
    (hker : maximalIdeal S ^ n * RingHom.ker (algebraMap S S') = ⊥)
    (hcok : maximalIdeal S ^ n • (⊤ : Submodule S S') ≤
      LinearMap.range (Algebra.linearMap S S')) : False := by
  obtain ⟨i, -, huniq⟩ :=
    IsLocalRing.existsUnique_isArtinianRing_or_regular_or_two_le_depth_or_exists_finite S
  have h3 : (2 : Fin 4) = i := huniq 2 (by simpa using hdep)
  have h4 : (3 : Fin 4) = i := huniq 3
    ⟨S', inferInstance, inferInstance, hnt, hfin, hnbij, hass, n, hker, hcok⟩
  exact absurd (h3.trans h4.symm) (by decide)

/-- If `R_𝔮` is a normal domain for all primes `𝔮 < 𝔭`, then so are the localizations of `R_𝔭` at
its non-maximal primes. -/
private lemma normal_localization_atPrime_of_forall_lt {R : Type u} [CommRing R]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]
    (h : ∀ q : Ideal R, ∀ _ : q.IsPrime, q < p →
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    ∀ P : Ideal (Localization.AtPrime p), ∀ _ : P.IsPrime,
      P ≠ maximalIdeal (Localization.AtPrime p) →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
  intro P hP hPne
  have : (P.comap (algebraMap R (Localization.AtPrime p))).IsPrime := hP.comap _
  have hle : P.comap (algebraMap R (Localization.AtPrime p)) ≤ p := by
    have h1 : P ≤ maximalIdeal (Localization.AtPrime p) := IsLocalRing.le_maximalIdeal hP.ne_top
    have h2 : P.under R ≤ (maximalIdeal (Localization.AtPrime p)).under R := Ideal.comap_mono h1
    rwa [IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p] at h2
  have hne : P.comap (algebraMap R (Localization.AtPrime p)) ≠ p := by
    intro hEq
    refine hPne ?_
    have h3 := IsLocalization.map_under p.primeCompl (Localization.AtPrime p) P
    rw [show P.under R = p from hEq, IsLocalization.AtPrime.map_eq_maximalIdeal] at h3
    exact h3.symm
  obtain ⟨hd, hi⟩ := h _ ‹_› (lt_of_le_of_ne hle hne)
  have e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := p.primeCompl) P
  exact ⟨MulEquiv.isDomain _ e.symm.toRingEquiv.toMulEquiv,
    IsIntegrallyClosed.of_equiv e.toRingEquiv⟩

/-! ### Conductors -/

/-- A finitely generated submodule all of whose elements die in a localization is annihilated by
a single element of the submonoid. -/
private lemma exists_mem_forall_mul_eq_zero_of_fg {S : Type u} [CommRing S] (W : Submonoid S)
    (A : Type u) [CommRing A] [Algebra S A] [IsLocalization W A] (I : Ideal S) (hI : I.FG)
    (h : ∀ c ∈ I, algebraMap S A c = 0) : ∃ s ∈ W, ∀ c ∈ I, s * c = 0 := by
  refine Submodule.fg_induction
    (motive := fun I _ ↦ (∀ c ∈ I, algebraMap S A c = 0) → ∃ s ∈ W, ∀ c ∈ I, s * c = 0)
    (fun x hx ↦ ?_) (fun N₁ N₂ h₁ h₂ ih₁ ih₂ hsup ↦ ?_) I hI h
  · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff W A x).1
      (hx x (Submodule.mem_span_singleton_self x))
    refine ⟨s, s.2, fun c hc ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hc
    simp only [smul_eq_mul]
    linear_combination d * hs
  · obtain ⟨s₁, hs₁, hz₁⟩ := ih₁ fun c hc ↦ hsup c (Submodule.mem_sup_left hc)
    obtain ⟨s₂, hs₂, hz₂⟩ := ih₂ fun c hc ↦ hsup c (Submodule.mem_sup_right hc)
    refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, fun c hc ↦ ?_⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Submodule.mem_sup.1 hc
    linear_combination s₂ * hz₁ c₁ hc₁ + s₁ * hz₂ c₂ hc₂

/-- If every element of a finitely generated module is carried into a submodule by some power of
`s`, then one power of `s` carries the whole module into it. -/
private lemma exists_pow_smul_mem {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (T : Submodule S M) (s : S) (hfg : (⊤ : Submodule S M).FG)
    (h : ∀ y : M, ∃ n : ℕ, s ^ n • y ∈ T) : ∃ n : ℕ, ∀ y : M, s ^ n • y ∈ T := by
  classical
  obtain ⟨t, ht⟩ := hfg
  choose f hf using h
  refine ⟨t.sup f, fun y ↦ ?_⟩
  have hle : (⊤ : Submodule S M) ≤ T.comap (LinearMap.lsmul S M (s ^ t.sup f)) := by
    rw [← ht, Submodule.span_le]
    intro z hz
    have hz' : s ^ t.sup f • z = s ^ (t.sup f - f z) • (s ^ f z • z) := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_coe.1 hz))]
    simpa [hz'] using T.smul_mem _ (hf z)
  simpa using hle (Submodule.mem_top (x := y))

/-- If `s x` lies in `S` then a power of `s` carries any element of `S[x]` into `S`. -/
private lemma exists_pow_mul_eq_algebraMap {S Q : Type*} [CommRing S] [CommRing Q] [Algebra S Q]
    {x : Q} {s a : S} (hsa : algebraMap S Q s * x = algebraMap S Q a) {y : Q}
    (hy : y ∈ Algebra.adjoin S ({x} : Set Q)) :
    ∃ (n : ℕ) (b : S), algebraMap S Q (s ^ n) * y = algebraMap S Q b := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy
  refine ⟨p.natDegree, Polynomial.eval a (p.scaleRoots s), ?_⟩
  rw [Polynomial.aeval_def, map_pow, ← Polynomial.eval₂_at_apply (algebraMap S Q) a, ← hsa,
    Polynomial.scaleRoots_eval₂_mul]

/-- If an element of the maximal ideal of `S` becomes a unit in `Q`, then the maximal ideal is not
associated to `S[x] ⊆ Q`. -/
private theorem maximalIdeal_notMem_associatedPrimes_adjoin {S Q : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] [CommRing Q] [Algebra S Q] (x : Q) {t : S}
    (htm : t ∈ maximalIdeal S) (ht : IsUnit (algebraMap S Q t)) :
    maximalIdeal S ∉ associatedPrimes S (Algebra.adjoin S ({x} : Set Q)) := by
  intro h
  obtain ⟨-, y, hy⟩ := Submodule.isAssociatedPrime_iff.1 h
  have hty : t • y = 0 :=
    (Submodule.mem_bot S).1 (Submodule.mem_colon.1 (hy ▸ htm) y (Set.mem_singleton y))
  have h0 : algebraMap S Q t * (y : Q) = 0 := by
    simpa [Algebra.smul_def] using congrArg Subtype.val hty
  obtain rfl : y = 0 := Subtype.ext (ht.mul_right_eq_zero.1 h0)
  refine (maximalIdeal.isMaximal S).ne_top (hy.trans ?_)
  ext c
  simp

/-- If the maximal ideal is the only prime that contains the conductor `(S : x)` of an integral
element `x`, then it lies in the radical of the conductor `(S : S[x])`. -/
private theorem maximalIdeal_le_radical_colon_adjoin {S : Type u} {Q : Type*} [CommRing S]
    [IsLocalRing S] [CommRing Q] [Algebra S Q] {x : Q}
    [Module.Finite S (Algebra.adjoin S ({x} : Set Q))]
    (hcond : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S →
      ∃ s ∈ q.primeCompl, ∃ a : S, algebraMap S Q s * x = algebraMap S Q a) :
    maximalIdeal S ≤ ((LinearMap.range (Algebra.linearMap S (Algebra.adjoin S ({x} : Set Q)))).colon
      Set.univ).radical := by
  refine maximalIdeal_le_radical_of_forall_not_le _ fun q hq hqm hCq ↦ ?_
  obtain ⟨s, hsq, a, hsa⟩ := hcond q hq hqm
  obtain ⟨n, hn⟩ := exists_pow_smul_mem
    (LinearMap.range (Algebra.linearMap S (Algebra.adjoin S ({x} : Set Q)))) s
    Module.Finite.fg_top fun y ↦ by
      obtain ⟨m, b, hb⟩ := exists_pow_mul_eq_algebraMap hsa y.2
      exact ⟨m, b, Subtype.ext (by simpa [Algebra.smul_def] using hb.symm)⟩
  exact hsq (hq.mem_of_pow_mem n (hCq (Submodule.mem_colon.2 fun y _ ↦ hn y)))

/-- Let `S` be a Noetherian local ring of depth at least `2` and let `x` in its total ring of
fractions be integral over `S`. If the maximal ideal is the only prime that contains the conductor
`(S : x)`, then `x ∈ S`. -/
private lemma exists_algebraMap_eq_of_conductor (S : Type u) [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] (Q : Type u) [CommRing Q] [Algebra S Q]
    [IsLocalization (nonZeroDivisors S) Q] (hdep : 2 ≤ Module.depth S (maximalIdeal S) S)
    {x : Q} (hxint : IsIntegral S x)
    (hcond : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S →
      ∃ s ∈ q.primeCompl, ∃ a : S, algebraMap S Q s * x = algebraMap S Q a) :
    ∃ c : S, algebraMap S Q c = x := by
  by_contra hcon
  have hinj : Function.Injective (algebraMap S Q) := IsLocalization.injective Q le_rfl
  have : Nontrivial Q := hinj.nontrivial
  have : Module.Finite S (Algebra.adjoin S ({x} : Set Q)) :=
    Algebra.finite_adjoin_simple_of_isIntegral hxint
  have hinj' : Function.Injective (algebraMap S (Algebra.adjoin S ({x} : Set Q))) :=
    Function.Injective.of_comp (f := Subtype.val) hinj
  obtain ⟨t, htm, ht⟩ := exists_mem_nonZeroDivisors_of_one_le_depth S (le_trans (by norm_num) hdep)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (maximalIdeal_le_radical_colon_adjoin hcond) (IsNoetherian.noetherian _)
  refine not_exists_finite_of_two_le_depth S hdep (Algebra.adjoin S ({x} : Set Q)) inferInstance
    inferInstance (fun hbij ↦ ?_) (maximalIdeal_notMem_associatedPrimes_adjoin x htm
      (IsLocalization.map_units Q ⟨t, ht⟩)) N ?_ ?_
  · obtain ⟨c, hc⟩ := hbij.2 ⟨x, Algebra.self_mem_adjoin_singleton S x⟩
    exact hcon ⟨c, congrArg Subtype.val hc⟩
  · rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj', Ideal.mul_bot]
  · exact Submodule.smul_le.2 fun c hc y _ ↦ Submodule.mem_colon.1 (hN hc) y (Set.mem_univ y)

/-! ### Domainhood from depth two -/

/-- Let the localizations of `S` at the non-maximal primes be domains, let `u v = 0` and let `y` be
the inverse of `u + v` in `Q`. Then the maximal ideal is the only prime that contains the conductor
of `u / (u + v)`. -/
private theorem exists_mul_eq_algebraMap_of_mul_eq_zero {S : Type u} {Q : Type*} [CommRing S]
    [IsLocalRing S] [CommRing Q] [Algebra S Q]
    (hloc : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S → IsDomain (Localization.AtPrime q))
    {u v : S} (huv : u * v = 0) {y : Q} (hy : algebraMap S Q (u + v) * y = 1) (q : Ideal S)
    (hq : q.IsPrime) (hqm : q ≠ maximalIdeal S) :
    ∃ s ∈ q.primeCompl, ∃ a : S, algebraMap S Q s * (algebraMap S Q u * y) = algebraMap S Q a := by
  have := hloc q hq hqm
  have h0 : algebraMap S (Localization.AtPrime q) u * algebraMap S (Localization.AtPrime q) v = 0 :=
    by rw [← map_mul, huv, map_zero]
  rcases mul_eq_zero.1 h0 with h | h
  · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ u).1 h
    exact ⟨s, s.2, 0, by rw [← mul_assoc, ← map_mul, hs, map_zero, zero_mul]⟩
  · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ v).1 h
    have hsu : (s : S) * u = (s : S) * (u + v) := by rw [mul_add, hs, add_zero]
    exact ⟨s, s.2, s, by rw [← mul_assoc, ← map_mul, hsu, map_mul, mul_assoc, hy, mul_one]⟩

/-- Let `S` be a Noetherian local ring of depth at least `2` whose localizations at the non-maximal
primes are domains. If `u v = 0` and `u + v` is a nonzerodivisor, then `u = 0` or `v = 0`. -/
private lemma false_of_mul_eq_zero_of_add_mem_nonZeroDivisors (S : Type u) [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] (Q : Type u) [CommRing Q] [Algebra S Q]
    [IsLocalization (nonZeroDivisors S) Q] (hdep : 2 ≤ Module.depth S (maximalIdeal S) S)
    (hloc : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S →
      IsDomain (Localization.AtPrime q))
    {u v : S} (hu : u ≠ 0) (hv : v ≠ 0) (huv0 : u * v = 0)
    (hnzd : u + v ∈ nonZeroDivisors S) : False := by
  have hinj : Function.Injective (algebraMap S Q) := IsLocalization.injective Q le_rfl
  obtain ⟨y, hy⟩ :=
    (IsLocalization.map_units Q (⟨u + v, hnzd⟩ : nonZeroDivisors S)).exists_right_inv
  -- `e = u / (u + v)` is idempotent and lies in `S`
  have huv : algebraMap S Q u * algebraMap S Q v = 0 := by rw [← map_mul, huv0, map_zero]
  rw [map_add] at hy
  have he : IsIdempotentElem (algebraMap S Q u * y) := by
    unfold IsIdempotentElem
    linear_combination (algebraMap S Q u * y) * hy - y ^ 2 * huv
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_conductor S Q hdep he.isIntegral
    (exists_mul_eq_algebraMap_of_mul_eq_zero hloc huv0 (by rwa [map_add]))
  have hcc : IsIdempotentElem c := hinj (by rw [map_mul, hc, he])
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with h | h
  · obtain rfl : c = 1 := h.mul_left_cancel (hcc.trans (mul_one c).symm)
    refine hv (hinj ?_)
    rw [map_one] at hc
    rw [map_zero]
    linear_combination algebraMap S Q v * hc + y * huv
  · obtain rfl : c = 0 := h.mul_left_cancel (by rw [sub_mul, one_mul, hcc, sub_self, mul_zero])
    refine hu (hinj ?_)
    rw [map_zero] at hc ⊢
    linear_combination (-(algebraMap S Q u)) * hy + (-(algebraMap S Q u) - algebraMap S Q v) * hc

/-- If the localizations of `S` at the non-maximal primes are domains, then for every `a` the
maximal ideal is the only prime that can contain both the annihilator `I` of `a` and the annihilator
of `I`. -/
private theorem maximalIdeal_le_radical_annihilator_sup {S : Type u} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S]
    (hloc : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S → IsDomain (Localization.AtPrime q))
    (a : S) :
    maximalIdeal S ≤ ((S ∙ a).annihilator ⊔ (S ∙ a).annihilator.annihilator).radical := by
  refine maximalIdeal_le_radical_of_forall_not_le _ fun q hq hqm hIJ ↦ ?_
  have := hloc q hq hqm
  by_cases ha : algebraMap S (Localization.AtPrime q) a = 0
  · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ a).1 ha
    exact s.2 (hIJ (Submodule.mem_sup_left ((Submodule.mem_annihilator_span_singleton _ _).2 hs)))
  · obtain ⟨s, hs, hz⟩ := exists_mem_forall_mul_eq_zero_of_fg q.primeCompl
      (Localization.AtPrime q) (S ∙ a).annihilator (IsNoetherian.noetherian _) fun c hc ↦ by
        have h : c * a = 0 := (Submodule.mem_annihilator_span_singleton _ _).1 hc
        exact (mul_eq_zero.1 ((map_mul _ c a).symm.trans (h ▸ map_zero _))).resolve_right ha
    exact hs (hIJ (Submodule.mem_sup_right (Submodule.mem_annihilator.2 hz)))

/-- A reduced Noetherian local ring of depth at least `2` is a domain if its localizations at the
non-maximal primes are. -/
private lemma isDomain_of_two_le_depth (S : Type u) [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] (hdep : 2 ≤ Module.depth S (maximalIdeal S) S)
    (hloc : ∀ q : Ideal S, ∀ _ : q.IsPrime, q ≠ maximalIdeal S →
      IsDomain (Localization.AtPrime q)) :
    IsDomain S := by
  refine @NoZeroDivisors.to_isDomain S _ _ ⟨fun {a b} hab ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  let I : Ideal S := (S ∙ a).annihilator
  have hI {c : S} : c ∈ I ↔ c * a = 0 := Submodule.mem_annihilator_span_singleton _ _
  have hIJ {u v : S} (hu : u ∈ I) (hv : v ∈ I.annihilator) : u * v = 0 :=
    (mul_comm u v).trans (Submodule.mem_annihilator.1 hv u hu)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (maximalIdeal_le_radical_annihilator_sup hloc a) (IsNoetherian.noetherian _)
  obtain ⟨t, htm, ht⟩ := exists_mem_nonZeroDivisors_of_one_le_depth S (le_trans (by norm_num) hdep)
  have htN := mem_nonZeroDivisors_iff.1 (pow_mem ht N)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hN (Ideal.pow_mem_pow htm N))
  refine false_of_mul_eq_zero_of_add_mem_nonZeroDivisors S (FractionRing S) hdep hloc ?_ ?_
    (hIJ hu hv) (huv ▸ pow_mem ht N)
  · rintro rfl
    rw [zero_add] at huv
    exact hcon.2 (htN.2 b (hIJ (hI.2 (by rwa [mul_comm])) (huv ▸ hv)))
  · rintro rfl
    rw [add_zero] at huv
    exact hcon.1 (htN.1 a (hI.1 (huv ▸ hu)))

/-- A reduced Noetherian local ring of depth at least `2` is integrally closed in its total ring of
fractions if its localizations at the non-maximal primes are normal domains. -/
private lemma isIntegrallyClosed_of_two_le_depth (S : Type u) [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [IsReduced S] (hdep : 2 ≤ Module.depth S (maximalIdeal S) S)
    (hloc : ∀ P : Ideal S, ∀ _ : P.IsPrime, P ≠ maximalIdeal S →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) :
    IsIntegrallyClosed S := by
  have : IsDomain S := isDomain_of_two_le_depth S hdep fun q hq hqm ↦ (hloc q hq hqm).1
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  refine exists_algebraMap_eq_of_conductor S (FractionRing S) hdep hx fun q hq hqm ↦ ?_
  have := (hloc q hq hqm).1
  have := (hloc q hq hqm).2
  obtain ⟨c, hc⟩ :=
    IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := Localization.AtPrime q))
  obtain ⟨⟨a, s⟩, hsa⟩ := IsLocalization.surj q.primeCompl c
  refine ⟨s, s.2, a, ?_⟩
  have h2 := congrArg (algebraMap (Localization.AtPrime q) (FractionRing S)) hsa
  rw [map_mul, hc, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
  rw [mul_comm]
  exact h2

/-- Let `(R_1)` and `(S_2)` hold at `𝔭`. If `R_𝔮` is a normal domain for all primes `𝔮 < 𝔭`, then so
is `R_𝔭`. -/
private theorem normal_atPrime_of_forall_lt {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (hR1 : p.height ≤ 1 → IsRegularLocalRing (Localization.AtPrime p))
    (hS2 : min 2 (ringKrullDim (Localization.AtPrime p)) ≤
      (Module.depth (Localization.AtPrime p) (IsLocalRing.maximalIdeal (Localization.AtPrime p))
        (Localization.AtPrime p) : WithBot ℕ∞))
    (h : ∀ q : Ideal R, ∀ _ : q.IsPrime, q < p →
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  by_cases h1 : p.height ≤ 1
  · exact normal_atPrime_of_height_le_one p (hR1 h1) h1
  have hdim : 2 ≤ ringKrullDim (Localization.AtPrime p) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact WithBot.coe_le_coe.2 (two_le_of_not_le_one h1)
  have hdep := two_le_depth_of_min_le _ hS2 hdim
  have hloc := normal_localization_atPrime_of_forall_lt p h
  have : IsReduced (Localization.AtPrime p) := isReduced_of_forall_isReduced_localization _
    (exists_mem_nonZeroDivisors_of_one_le_depth _ (le_trans (by norm_num) hdep))
    fun P hP hPne ↦ have := (hloc P hP hPne).1; inferInstance
  exact ⟨isDomain_of_two_le_depth _ hdep fun q hq hqm ↦ (hloc q hq hqm).1,
    isIntegrallyClosed_of_two_le_depth _ hdep hloc⟩

/-- A Noetherian ring that satisfies `(R_1)` and `(S_2)` is normal. See also [EGA, IV 7.3.9],
[SGA, 2 XI 3.11]. -/
private lemma isIntegrallyClosed_of_isRegularLocalRing_of_min_le_depth {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    (hR1 : ∀ (p : Ideal R) [p.IsPrime], p.height ≤ 1 →
        IsRegularLocalRing (Localization.AtPrime p))
    (hS2 : ∀ (p : Ideal R) [p.IsPrime],
        min 2 (ringKrullDim (Localization.AtPrime p)) ≤
          (Module.depth (Localization.AtPrime p)
            (IsLocalRing.maximalIdeal (Localization.AtPrime p))
            (Localization.AtPrime p) : WithBot ℕ∞)) :
    ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  intro p hp
  induction h : p.height using WellFoundedLT.induction generalizing p with
  | ind n ih =>
    exact normal_atPrime_of_forall_lt p (hR1 p) (hS2 p) fun q hq hqp ↦
      ih _ (h ▸ Ideal.height_strict_mono_of_isPrime hqp) q rfl

/-- A Noetherian ring `R` is normal if and only if it satisfies `(R_1)` and `(S_2)`: `R_𝔭` is
regular for all primes `𝔭` of height at most `1`, and `depth R_𝔭 ≥ min{2, dim R_𝔭}` for all primes
`𝔭`. See also [EGA, IV 5.8.6], [SGA, 2 XI 3.11]. -/
@[stacks 031S]
theorem
    _root_.isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth
    {R : Type*} [CommRing R] [IsNoetherianRing R] :
    (∀ (p : Ideal R) [p.IsPrime],
        IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) ↔
      (∀ (p : Ideal R) [p.IsPrime], p.height ≤ 1 →
          IsRegularLocalRing (Localization.AtPrime p)) ∧
        ∀ (p : Ideal R) [p.IsPrime],
          min 2 (ringKrullDim (Localization.AtPrime p)) ≤
            (Module.depth (Localization.AtPrime p)
              (IsLocalRing.maximalIdeal (Localization.AtPrime p))
              (Localization.AtPrime p) : WithBot ℕ∞) :=
  ⟨isRegularLocalRing_and_min_le_depth_of_isIntegrallyClosed, fun h ↦
    isIntegrallyClosed_of_isRegularLocalRing_of_min_le_depth h.1 h.2⟩

end DCAG.Serre.NormalityCriterion
