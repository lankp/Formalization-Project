/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MinimalPrimes/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.Tactic.Ring
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Minimal primes of reduced rings

Let `R` be reduced. The natural map `R → ∏ R_𝔭`, over the minimal primes `𝔭`, is injective, its
factors are fields, and the union of the minimal primes is the set of zero divisors of `R`.

## Main definitions

* `localizationProdMap`: the natural map `R → ∏ R_𝔭`.
* `zeroDivisorSet`: the set of zero divisors of `R`.

## Main results

* `isField_localizationAtPrime_of_minimal`: `R_𝔭` is a field for a minimal prime `𝔭`.
* `localizationProdMap_injective`: `R → ∏ R_𝔭` is injective.
* `iUnion_minimalPrimes_eq_zeroDivisors`: the union of the minimal primes is the set of zero
  divisors.
* `PrimeSpectrum.exists_disjoint_basicOpen_of_mem_minimalPrimes`: a minimal prime outside a
  quasi-compact open `W` has a neighbourhood `D(f)` disjoint from `W`, for any `R`.

## References

* [Stacks Project, Tag 00EV](https://stacks.math.columbia.edu/tag/00EV)
* [Stacks Project, Tag 00EW](https://stacks.math.columbia.edu/tag/00EW)
-/

@[expose] public section

variable (R : Type*) [CommSemiring R]

/-- The natural ring map `R → ∏ R_𝔭`, over the minimal primes `𝔭` of `R`. -/
noncomputable def localizationProdMap :
    R →+* (∀ p : minimalPrimes R, @Localization.AtPrime R _ p.1 p.2.isPrime) :=
  RingHom.pi (fun p ↦
    haveI : p.val.IsPrime := p.property.isPrime
    algebraMap R (Localization.AtPrime (p.val : Ideal R)))

/-- The component of `localizationProdMap R x` at `𝔭` is the image of `x` in `R_𝔭`. -/
@[simp]
theorem localizationProdMap_apply (x : R) (p : minimalPrimes R) :
    haveI := p.2.isPrime
    localizationProdMap R x p = algebraMap R (Localization.AtPrime p.1) x :=
  rfl

/-- The set of zero divisors of `R`: the `x` with `x * y = 0` for some `y ≠ 0`. -/
def zeroDivisorSet : Set R := { x : R | ∃ y : R, y ≠ 0 ∧ x * y = 0 }

variable {R} in
/-- An element `x` is a zero divisor if and only if `x * y = 0` for some `y ≠ 0`. -/
theorem mem_zeroDivisorSet {x : R} : x ∈ zeroDivisorSet R ↔ ∃ y, y ≠ 0 ∧ x * y = 0 := Iff.rfl

/-- The nilradical is the intersection of the minimal primes. -/
@[ega "0 1.1.1" "Case a = (0)"]
lemma nilradical_eq_sInf_minimalPrimes :
    nilradical R = sInf (minimalPrimes R) :=
  (Ideal.sInf_minimalPrimes (I := ⊥)).symm

/-- In a reduced ring the intersection of the minimal primes is zero. -/
@[ega "0 1.1.1" "special case", ega "IV 20.1.3.1" "partial"]
lemma sInf_minimalPrimes_eq_bot [IsReduced R] :
    sInf (minimalPrimes R) = (⊥ : Ideal R) :=
  (nilradical_eq_sInf_minimalPrimes R).symm.trans (nilradical_eq_zero R)

/-- An element of a reduced ring is zero if and only if it lies in every minimal prime. -/
@[ega "IV 20.1.3.1" "affine zero detection"]
lemma eq_zero_iff_mem_all_minimalPrimes [IsReduced R] (x : R) :
    x = 0 ↔ ∀ p ∈ minimalPrimes R, x ∈ p := by
  refine ⟨fun hx p _ ↦ hx ▸ p.zero_mem, fun hx ↦ ?_⟩
  have hmem : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
  rwa [sInf_minimalPrimes_eq_bot, Ideal.mem_bot] at hmem

/-- The localization at a minimal prime has Krull dimension at most `0`. -/
@[ega "0 1.5.8" "more general", ega "I 7.1.5" "special case"]
lemma krullDimLE_localization_atPrime_minimal
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    Ring.KrullDimLE 0 (Localization.AtPrime p) :=
  have := hp.isPrime
  .of_isLocalization p hp _

/-- The localization of a reduced ring at a minimal prime is a field. -/
@[stacks 00EW "2, the factors are fields",
  ega "0 1.5.8" "reduced ring",
  ega "IV 20.1.3.1" "field-stalk clause"]
lemma isField_localizationAtPrime_of_minimal (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    IsField (Localization.AtPrime p) := by
  have := hp.isPrime
  have := krullDimLE_localization_atPrime_minimal R p hp
  exact Ring.KrullDimLE.isField_of_isReduced

/-- The image of `x` in `R_p` is zero if and only if some `s ∉ p` kills `x`. -/
lemma algebraMap_eq_zero_iff_atPrime
    (p : Ideal R) [p.IsPrime] (x : R) :
    (algebraMap R (Localization.AtPrime p)) x = 0 ↔
      ∃ s : p.primeCompl, (s : R) * x = 0 :=
  IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x

/-- For a minimal prime `p` of a reduced ring the elements of `p` map to zero in `R_p`. -/
lemma algebraMap_eq_zero_of_mem_minimalPrime (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (x : R) (hx : x ∈ p) :
    haveI : p.IsPrime := hp.isPrime
    (algebraMap R (Localization.AtPrime p)) x = 0 := by
  have := hp.isPrime
  have hField := isField_localizationAtPrime_of_minimal R p hp
  by_contra hne
  obtain ⟨b, hb⟩ := hField.mul_inv_cancel hne
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mp
    ⟨⟨_, b, hb, (hField.mul_comm _ _).trans hb⟩, rfl⟩ hx

/-- If `s * x = 0` and `s ∉ p` for a prime `p`, then `x ∈ p`. -/
lemma mem_prime_of_smul_eq_zero
    (p : Ideal R) [hp : p.IsPrime] (x s : R) (hs : s ∉ p) (h : s * x = 0) :
    x ∈ p :=
  (hp.mem_or_mem (h ▸ p.zero_mem : s * x ∈ p)).resolve_left hs

/-- For a reduced ring `R` the map `R → ∏ R_𝔭`, over the minimal primes `𝔭`, is injective. -/
@[stacks 00EW]
theorem localizationProdMap_injective (R : Type*) [CommRing R] [IsReduced R] :
    Function.Injective (localizationProdMap R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (eq_zero_iff_mem_all_minimalPrimes R x).mpr fun p hp ↦ ?_
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp (by simpa using congrFun hx ⟨p, hp⟩)
  exact mem_prime_of_smul_eq_zero R p x s s.property hs

/-- In a reduced ring every element of a minimal prime is a zero divisor. -/
@[ega "IV 20.1.3.1" "converse direction"]
lemma mem_minimalPrime_imp_zeroDivisor (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (x : R) (hx : x ∈ p) :
    x ∈ zeroDivisorSet R := by
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp
    (algebraMap_eq_zero_of_mem_minimalPrime R p hp x hx)
  exact mem_zeroDivisorSet.mpr
    ⟨s, fun h0 ↦ s.property (h0 ▸ p.zero_mem), (mul_comm _ _).trans hs⟩

/-- In a reduced ring every zero divisor lies in a minimal prime. -/
@[ega "IV 20.1.3.1" "partial, special case"]
lemma zeroDivisor_imp_mem_minimalPrime [IsReduced R]
    (x : R) (hx : x ∈ zeroDivisorSet R) :
    ∃ p ∈ minimalPrimes R, x ∈ p := by
  obtain ⟨y, hy, hxy⟩ := mem_zeroDivisorSet.mp hx
  obtain ⟨p, hp, hyp⟩ : ∃ p ∈ minimalPrimes R, y ∉ p := by
    by_contra hall
    push Not at hall
    exact hy ((eq_zero_iff_mem_all_minimalPrimes R y).mpr hall)
  have := hp.isPrime
  exact ⟨p, hp, mem_prime_of_smul_eq_zero R p x y hyp ((mul_comm _ _).trans hxy)⟩

/-- The union of the minimal primes of a reduced ring is its set of zero divisors. -/
@[stacks 00EW "3", ega "IV 20.1.3.1" "special case"]
theorem iUnion_minimalPrimes_eq_zeroDivisors (R : Type*) [CommRing R] [IsReduced R] :
    (⋃ p ∈ minimalPrimes R, (p : Set R)) = zeroDivisorSet R := by
  ext x
  simp only [Set.mem_iUnion₂, SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨p, hp, hxp⟩ ↦ mem_minimalPrime_imp_zeroDivisor R p hp x hxp,
    zeroDivisor_imp_mem_minimalPrime R x⟩

open PrimeSpectrum TopologicalSpace

/-- For `g` in a minimal prime `𝔭` there are `s ∉ 𝔭` and `k` with `s * g ^ k = 0`. -/
private lemma exists_mul_pow_eq_zero_of_mem_minimalPrimes
    {R : Type*} [CommSemiring R] {𝔭 : Ideal R} (h𝔭min : 𝔭 ∈ minimalPrimes R)
    {g : R} (hg : g ∈ 𝔭) :
    ∃ (s : R) (k : ℕ), s ∉ 𝔭 ∧ s * g ^ k = 0 := by
  have : 𝔭.IsPrime := h𝔭min.isPrime
  set S := Localization.AtPrime 𝔭
  have := krullDimLE_localization_atPrime_minimal R 𝔭 h𝔭min
  have hg_max : algebraMap R S g ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔭 g).mpr hg
  rw [(Ring.KrullDimLE.nilradical_eq_maximalIdeal S).symm, mem_nilradical] at hg_max
  obtain ⟨n, hn⟩ := hg_max
  rw [← map_pow, algebraMap_eq_zero_iff_atPrime] at hn
  obtain ⟨⟨s, hs⟩, hsg⟩ := hn
  exact ⟨s, n, hs, by simpa using hsg⟩

/-- For a finite subset `gs` of a minimal prime `𝔭` there is `f ∉ 𝔭` such that `f * g` is nilpotent
for all `g ∈ gs`. -/
private lemma exists_isNilpotent_mul_of_finset
    {R : Type*} [CommSemiring R] {𝔭 : Ideal R} (h𝔭min : 𝔭 ∈ minimalPrimes R)
    (gs : Finset R) (hgs : ∀ g ∈ gs, g ∈ 𝔭) : ∃ f ∉ 𝔭, ∀ g ∈ gs, IsNilpotent (f * g) := by
  classical
  have := h𝔭min.isPrime
  choose! s k hs hsk using fun g hg ↦ exists_mul_pow_eq_zero_of_mem_minimalPrimes h𝔭min (hgs g hg)
  refine ⟨∏ g ∈ gs, s g, fun h ↦ ?_, fun g hg ↦ ⟨k g + 1, ?_⟩⟩
  · obtain ⟨g, hg, hgs⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hs g hg hgs
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hg
    rw [hc, show (s g * c * g) ^ (k g + 1) =
      s g * g ^ k g * (s g ^ k g * c ^ (k g + 1) * g) by ring, hsk g hg, zero_mul]

/-- Let `𝔭` be a minimal prime of `R`, and `W ⊆ Spec R` a quasi-compact open that does not contain
`𝔭`. Then `D(f)` is disjoint from `W` for some `f ∉ 𝔭`. -/
@[stacks 00EV]
theorem PrimeSpectrum.exists_disjoint_basicOpen_of_mem_minimalPrimes
    {R : Type*} [CommSemiring R]
    {𝔭 : Ideal R} (h𝔭min : 𝔭 ∈ minimalPrimes R)
    {W : TopologicalSpace.Opens (PrimeSpectrum R)}
    (hW : IsCompact (W : Set (PrimeSpectrum R)))
    (h𝔭W : (⟨𝔭, h𝔭min.isPrime⟩ : PrimeSpectrum R) ∉ W) :
    ∃ f ∉ 𝔭,
      Disjoint (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))
        (W : Set (PrimeSpectrum R)) := by
  obtain ⟨gs, hgs⟩ := isCompact_isOpen_iff.1 ⟨hW, W.2⟩
  have h𝔭 : ∀ g ∈ gs, g ∈ 𝔭 := by
    rw [← SetLike.mem_coe, ← hgs, Set.notMem_compl_iff] at h𝔭W
    exact fun g hg ↦ h𝔭W hg
  obtain ⟨f, hf, hfg⟩ := exists_isNilpotent_mul_of_finset h𝔭min gs h𝔭
  refine ⟨f, hf, Set.disjoint_left.2 fun q hfq hq ↦ ?_⟩
  rw [← hgs] at hq
  exact hq fun g hg ↦ (q.2.mem_or_mem (nilradical_le_prime q.asIdeal (hfg g hg))).resolve_left hfq
