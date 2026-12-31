/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Serre/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Bound
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Serre's criterion for reducedness

## Main definitions

* `HasS1`: the condition `(S_1)` for a ring.

The condition `(R_0)` is `HasPropertyRk` for `k = 0`.

A Noetherian ring is reduced if and only if it satisfies both.

## References

* [Stacks Project, Tag 031R](https://stacks.math.columbia.edu/tag/031R)
-/

@[expose] public section

open Ring

/-- The condition `(S_1)`: `depth R_p ≥ min {1, ht(p)}` for all primes `p`. See also
[EGA, IV 5.7.2], [EGA, IV 7.5.3]. -/
@[ega "IV 5.7.3"]
def HasS1 (R : Type*) [CommRing R] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    min 1 p.height ≤
      Module.depthSup (Localization.AtPrime p)
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)

/-- A reduced Noetherian local ring of dimension `0` is regular. -/
theorem IsRegularLocalRing.of_isReduced_of_ringKrullDim_eq_zero (S : Type*) [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] [IsReduced S] (h : ringKrullDim S = 0) :
    IsRegularLocalRing S := by
  have : Ring.KrullDimLE 0 S := Ring.krullDimLE_iff.mpr h.le
  have : IsArtinianRing S :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  have hm := IsLocalRing.isField_iff_maximalIdeal_eq.mp
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing S)
  exact ⟨by rw [hm, Submodule.spanFinrank_bot, h, Nat.cast_zero]⟩

/-- A regular local ring of dimension `0` is a field. -/
theorem IsRegularLocalRing.isField_of_ringKrullDim_eq_zero (S : Type*) [CommRing S]
    [IsRegularLocalRing S] (h : ringKrullDim S = 0) : IsField S := by
  have hm := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).trans h
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr
    ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp
      (by exact_mod_cast hm))

/-- A reduced Noetherian ring has property `(R_0)`. See also [EGA, IV 3.2.1], [EGA, IV 5.8.5],
[EGA, IV 7.3.9]. -/
theorem hasPropertyRk_zero_of_isReduced (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsReduced R] : HasPropertyRk R 0 := by
  intro p _ hp
  exact .of_isReduced_of_ringKrullDim_eq_zero _ (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
      show p.height = 0 by simpa using hp,
      WithBot.coe_zero])

/-- If `q` is the annihilator of `y`, then `r ∈ q` if and only if `r * y = 0`. -/
private theorem mem_iff_mul_eq_zero_of_eq_colon {S : Type*} [CommRing S] {q : Ideal S} {y : S}
    (hy : q = (⊥ : Submodule S S).colon {y}) (r : S) : r ∈ q ↔ r * y = 0 := by
  rw [hy, Submodule.mem_colon_singleton]
  simp [Submodule.mem_bot, smul_eq_mul]

/-- If a prime `q` is the annihilator of `y`, then `y` does not vanish in `R_q`. -/
private theorem algebraMap_atPrime_ne_zero_of_eq_colon {S : Type*} [CommRing S] {q : Ideal S}
    [q.IsPrime] {y : S} (hy : q = (⊥ : Submodule S S).colon {y}) :
    algebraMap S (Localization.AtPrime q) y ≠ 0 := by
  intro h
  rw [IsLocalization.map_eq_zero_iff q.primeCompl] at h
  obtain ⟨m, hm⟩ := h
  exact m.property ((mem_iff_mul_eq_zero_of_eq_colon hy m).mpr hm)

/-- In a reduced Noetherian ring, every associated prime is a minimal prime. -/
private theorem assoc_mem_minimalPrimes_of_isReduced {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsReduced S] (q : Ideal S) (hq : q ∈ associatedPrimes S S) :
    q ∈ minimalPrimes S := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hq
  obtain ⟨hp, x, hx⟩ := hq
  have := hp
  have hmemq := mem_iff_mul_eq_zero_of_eq_colon hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hp.ne_top (Ideal.eq_top_iff_one _ |>.mpr ((hmemq 1).mpr (by simp)))
  have hxnil : x ∉ nilradical S := by
    rw [nilradical_eq_zero S]; simpa using hx0
  rw [nilradical_eq_sInf_minimalPrimes] at hxnil
  rw [Submodule.mem_sInf] at hxnil
  push Not at hxnil
  obtain ⟨p0, hp0mem, hxp0⟩ := hxnil
  obtain ⟨⟨hp0prime, _⟩, hp0min⟩ := hp0mem
  have : Ideal.IsPrime p0 := hp0prime
  have hqsub : q ≤ p0 := by
    intro r hr
    have : r * x ∈ p0 := by rw [(hmemq r).mp hr]; exact p0.zero_mem
    rcases hp0prime.mem_or_mem this with h | h
    · exact h
    · exact absurd h hxp0
  have hp0q : p0 ≤ q := hp0min ⟨hp, bot_le⟩ hqsub
  have hqp0 : q = p0 := le_antisymm hqsub hp0q
  rw [hqp0]
  exact ⟨⟨hp0prime, bot_le⟩, hp0min⟩

/-- A reduced Noetherian local ring of positive Krull dimension has a regular element in its
maximal ideal. -/
theorem exists_regular_mem_maximalIdeal {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [IsReduced S] (hpos : 0 < ringKrullDim S) :
    ∃ t ∈ IsLocalRing.maximalIdeal S, IsSMulRegular S t := by
  by_contra hcon
  push Not at hcon
  have hmsub : (IsLocalRing.maximalIdeal S : Set S) ⊆ ⋃ p ∈ associatedPrimes S S, (p : Set S) := by
    rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors S]
    intro t ht
    simp only [Set.mem_compl_iff, SetLike.mem_coe]
    intro htnzd
    exact hcon t ht (Module.Flat.isSMulRegular_of_nonZeroDivisors htnzd)
  set sFin := (associatedPrimes.finite S S).toFinset with hsFin
  have hbiUnion : (⋃ p ∈ associatedPrimes S S, (p : Set S))
      = ⋃ i ∈ (sFin : Set (Ideal S)), ((id i : Ideal S) : Set S) := by
    rw [hsFin]; simp
  rw [hbiUnion] at hmsub
  obtain ⟨q0, hq0⟩ := associatedPrimes.nonempty S S
  have hprime_all : ∀ i ∈ sFin, i ≠ q0 → i ≠ q0 → (id i).IsPrime := by
    intro i hi _ _
    rw [hsFin, Set.Finite.mem_toFinset] at hi
    exact hi.isPrime
  obtain ⟨q, hqFin, hmq⟩ := (Ideal.subset_union_prime q0 q0 hprime_all).mp hmsub
  rw [hsFin, Set.Finite.mem_toFinset] at hqFin
  have hqle : q ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hqFin.isPrime.ne_top
  have hqeq : q = IsLocalRing.maximalIdeal S := le_antisymm hqle hmq
  have hqmin : q ∈ minimalPrimes S := assoc_mem_minimalPrimes_of_isReduced q hqFin
  have := hqFin.isPrime
  have hqheight : q.height = 0 := Ideal.height_eq_zero_iff.mpr hqmin
  have hheightdim := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
  rw [← hqeq, hqheight] at hheightdim
  rw [← hheightdim] at hpos
  exact absurd hpos (by simp)

/-- A regular element in the maximal ideal of a local ring witnesses depth `≥ 1`. -/
private theorem one_le_depth_of_regular {S : Type*} [CommRing S] [IsLocalRing S] (t : S)
    (ht : t ∈ IsLocalRing.maximalIdeal S) (htreg : IsSMulRegular S t) :
    1 ≤ Module.depthSup S (IsLocalRing.maximalIdeal S) S := by
  rw [Module.depthSup]
  apply le_sSup
  refine ⟨[t], by simp, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ht
  · rw [RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨htreg, ?_⟩
    have : Nontrivial (QuotSMulTop t S) := by
      apply (Submodule.Quotient.nontrivial_iff).mpr
      intro h
      have h1 : (1 : S) ∈ (⊤ : Submodule S S) := trivial
      rw [← h] at h1
      rw [Submodule.mem_smul_pointwise_iff_exists] at h1
      obtain ⟨a, _, ha⟩ := h1
      rw [smul_eq_mul] at ha
      have hu : IsUnit t := IsUnit.of_mul_eq_one a ha
      exact IsLocalRing.maximalIdeal.isMaximal S |>.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)
    exact RingTheory.Sequence.IsRegular.nil S _

/-- A reduced Noetherian ring satisfies `(S_1)`. See also [EGA, IV 12.1.8], [EGA, IV 3.2.1],
[EGA, IV 5.8.5], [EGA, IV 7.3.9]. -/
theorem hasS1_of_isReduced (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsReduced R] : HasS1 R := by
  intro p _
  rcases eq_or_ne p.height 0 with hh | hh
  · rw [hh]; simp
  · have h1 : (1 : ℕ∞) ≤ p.height := Order.one_le_iff_ne_zero.mpr hh
    rw [min_eq_left h1]
    have hpos : 0 < ringKrullDim (Localization.AtPrime p) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
      have hle : (1 : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) := by exact_mod_cast h1
      exact lt_of_lt_of_le (by simp) hle
    obtain ⟨t, htmem, htreg⟩ := exists_regular_mem_maximalIdeal (S := Localization.AtPrime p) hpos
    exact one_le_depth_of_regular t htmem htreg

/-- `1 ≤ depth I M` yields an `M`-regular element of `I`. -/
private theorem one_le_depth_exists {A : Type*} [CommRing A] (I : Ideal A) (M : Type*)
    [AddCommGroup M] [Module A M] (h : 1 ≤ Module.depthSup A I M) :
    ∃ r ∈ I, IsSMulRegular M r := by
  by_contra hcon
  push Not at hcon
  have hle : Module.depthSup A I M ≤ 0 := by
    rw [Module.depthSup]
    apply sSup_le
    intro n hn
    obtain ⟨rs, hlen, hmem, hreg⟩ := hn
    match rs with
    | [] => simpa using hlen.symm
    | r :: t =>
      exfalso
      rw [RingTheory.Sequence.isRegular_cons_iff] at hreg
      exact hcon r (hmem r (by simp)) hreg.left
  exact absurd (le_trans h hle) (by simp)

/-- If a Noetherian ring satisfies `(R_0)` and `(S_1)`, then its localizations at associated primes
are reduced. -/
private theorem isReduced_localization_of_associated {R : Type*} [CommRing R] [IsNoetherianRing R]
    (hR0 : HasPropertyRk R 0) (hS1 : HasS1 R) (q : Ideal R) [hq : q.IsPrime] (y : R)
    (hy : q = (⊥ : Submodule R R).colon {y}) :
    IsReduced (Localization.AtPrime q) := by
  have hmemq := mem_iff_mul_eq_zero_of_eq_colon hy
  have hheight : q.height = 0 := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ q.height := Order.one_le_iff_ne_zero.mpr hne
    have hdepth : 1 ≤ Module.depthSup (Localization.AtPrime q)
        (IsLocalRing.maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) := by
      have := hS1 q
      rwa [min_eq_left h1] at this
    obtain ⟨t, htmem, htreg⟩ := one_le_depth_exists _ _ hdepth
    have hkill : t * algebraMap R (Localization.AtPrime q) y = 0 := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)] at htmem
      have hsub : Ideal.map (algebraMap R (Localization.AtPrime q)) q ≤
          (Submodule.span (Localization.AtPrime q)
            {algebraMap R (Localization.AtPrime q) y}).annihilator := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, smul_eq_mul, ← map_mul]
        rw [(hmemq a).mp ha, map_zero]
      have hmem2 := hsub htmem
      rwa [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hmem2
    have hw0 : algebraMap R (Localization.AtPrime q) y = 0 := by
      have heq : t • algebraMap R (Localization.AtPrime q) y
          = t • (0 : Localization.AtPrime q) := by simpa using hkill
      exact htreg heq
    exact algebraMap_atPrime_ne_zero_of_eq_colon hy hw0
  have := hR0 q (by simp [hheight])
  let := (IsRegularLocalRing.isField_of_ringKrullDim_eq_zero (Localization.AtPrime q) (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), hheight,
      WithBot.coe_zero])).toField
  infer_instance

/-- A Noetherian ring with properties `(R_0)` and `(S_1)` is reduced. See also [EGA, IV 3.2.1],
[EGA, IV 5.8.5], [EGA, IV 7.3.9]. -/
theorem isReduced_of_hasPropertyRk_zero_of_hasS1 (R : Type*) [CommRing R] [IsNoetherianRing R]
    (hR0 : HasPropertyRk R 0) (hS1 : HasS1 R) : IsReduced R := by
  refine (isReduced_iff R).mpr fun x hx ↦ by_contra fun hx0 ↦ ?_
  -- the annihilator of `x ≠ 0` lies in an associated prime `q`, so `x ≠ 0` in the reduced ring
  -- `R_q`
  obtain ⟨q, hq, hxq⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x hx0
  obtain ⟨_, z, hz⟩ := (isAssociatedPrime_iff ..).mp hq
  have := isReduced_localization_of_associated hR0 hS1 q z hz
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) x).mp
    (hx.map (algebraMap R (Localization.AtPrime q))).eq_zero
  exact s.2 (hxq (Submodule.mem_colon_singleton.mpr hs))

/-- A Noetherian ring `R` is reduced if and only if it has both property `(R_0)` and property
`(S_1)`. See also [EGA, IV 12.1.8], [EGA, IV 3.2.1], [EGA, IV 5.8.5], [EGA, IV 7.3.9]. -/
@[stacks 031R]
theorem isReduced_iff_hasPropertyRk_zero_and_hasS1 (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsReduced R ↔ HasPropertyRk R 0 ∧ HasS1 R := by
  constructor
  · intro hred
    exact ⟨hasPropertyRk_zero_of_isReduced R, hasS1_of_isReduced R⟩
  · rintro ⟨hR0, hS1⟩
    exact isReduced_of_hasPropertyRk_zero_of_hasS1 R hR0 hS1
