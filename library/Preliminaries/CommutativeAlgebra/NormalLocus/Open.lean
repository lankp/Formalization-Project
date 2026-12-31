/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NormalLocus/Open.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated

/-!
# The normal locus of a Noetherian domain

## Main results

* `PrimeSpectrum.isOpen_setOf_isIntegrallyClosed_atPrime`: if `R_f` is normal for some `f ≠ 0`, the
  primes `𝔭` with `R_𝔭` normal form an open set.

## References

* [Stacks Project, Tag 0332](https://stacks.math.columbia.edu/tag/0332)
-/

@[expose] public section

open nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Let `L` be a localization of a domain `R` with `R ⊆ L ⊆ K = Frac R`. Then `L` is integrally
closed if and only if every element of `K` that is integral over `R` lies in `L`. -/
private lemma isIntegrallyClosed_iff_forall_isIntegral (S : Submonoid R) (L : Type*) [CommRing L]
    [Algebra R L] [IsLocalization S L] (hS : S ≤ R⁰) :
    IsIntegrallyClosed L ↔ ∀ x : FractionRing R, IsIntegral R x →
      ∃ s ∈ S, ∃ r, algebraMap R (FractionRing R) r = s • x := by
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe L (FractionRing R) S R⁰ hS
  have := IsLocalization.localization_isScalarTower_of_submonoid_le L (FractionRing R) S R⁰ hS
  have : IsFractionRing L (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S L (FractionRing R)
  rw [isIntegrallyClosed_iff (FractionRing R)]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := h (hx.tower_top (A := L))
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S y
    refine ⟨s, s.2, r, ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R L (FractionRing R) r, ← hrs, map_mul,
      ← IsScalarTower.algebraMap_apply, mul_comm]
  · obtain ⟨s, hs⟩ := hx.exists_multiple_integral_of_isLocalization S x
    obtain ⟨t, ht, r, hr⟩ := h _ hs
    refine ⟨IsLocalization.mk' L r (⟨t, ht⟩ * s), ?_⟩
    have h0 : algebraMap R (FractionRing R) (t * s) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hS (mul_mem ht s.2))
    refine mul_right_cancel₀ h0 ?_
    have := congrArg (algebraMap L (FractionRing R)) (IsLocalization.mk'_spec L r (⟨t, ht⟩ * s))
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hr,
      Submonoid.smul_def, smul_smul, Algebra.smul_def] at this
    exact this.trans (mul_comm _ _)

variable (R) in
/-- The quotient of the integral closure of `R` in its field of fractions by `R`. -/
private abbrev NormalizationQuotient : Type _ :=
  integralClosure R (FractionRing R) ⧸
    LinearMap.range (Algebra.linearMap R (integralClosure R (FractionRing R)))

omit [IsDomain R] in
private lemma smul_mk_eq_zero_iff {x : integralClosure R (FractionRing R)} {s : R} :
    s • (Submodule.Quotient.mk x : NormalizationQuotient R) = 0 ↔
      ∃ r, algebraMap R (FractionRing R) r = s • (x : FractionRing R) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun r ↦ Subtype.ext_iff

/-- `R_𝔭` is normal if and only if `𝔭` is not in the support of `R' ⧸ R`, for `R'` the integral
closure of `R`. -/
private lemma isIntegrallyClosed_atPrime_iff_notMem_support (p : PrimeSpectrum R) :
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal) ↔
      p ∉ Module.support R (NormalizationQuotient R) := by
  rw [isIntegrallyClosed_iff_forall_isIntegral p.asIdeal.primeCompl _
    p.asIdeal.primeCompl_le_nonZeroDivisors, Module.notMem_support_iff',
    (Submodule.Quotient.mk_surjective _).forall]
  simp [smul_mk_eq_zero_iff, Subtype.forall, mem_integralClosure_iff]

/-- If `R_f` is normal, the associated primes of `R' ⧸ R`, for `R'` the integral closure of `R`, are
associated primes of `R ⧸ fR`. -/
private lemma associatedPrimes_normalizationQuotient_subset [IsNoetherianRing R] {f : R}
    (hf : f ≠ 0) (hf' : IsIntegrallyClosed (Localization.Away f)) :
    associatedPrimes R (NormalizationQuotient R) ⊆ associatedPrimes R (R ⧸ Ideal.span {f}) := by
  intro q hq
  obtain ⟨hqp, y, hy⟩ := isAssociatedPrime_iff.1 hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hmem (a : R) : a ∈ q ↔ ∃ r, algebraMap R (FractionRing R) r = a • (x : FractionRing R) := by
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk_eq_zero_iff]
  -- `f` lies in `q`, so `f x` is an element `b` of `R`, and `q` is the annihilator of its class.
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isIntegrallyClosed_iff_forall_isIntegral (.powers f)
    (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)).1 hf' x x.2
  obtain ⟨b, hb⟩ := (hmem f).1 (hqp.mem_of_pow_mem n ((hmem _).2 hn))
  refine isAssociatedPrime_iff.2 ⟨hqp, Ideal.Quotient.mk _ b, Ideal.ext fun a ↦ ?_⟩
  have h0 : algebraMap R (FractionRing R) f ≠ 0 := by simpa using hf
  rw [hmem, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.mk_eq_mk,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
  refine exists_congr fun r ↦ ?_
  rw [← (IsFractionRing.injective R (FractionRing R)).eq_iff, smul_eq_mul, map_mul, map_mul, hb,
    ← mul_left_inj' h0, Algebra.smul_def, Algebra.smul_def]
  ring_nf

/-- Let `R` be a Noetherian domain. If there is a nonzero `f ∈ R` such that `R_f` is normal, then
the set of primes `𝔭` of `R` with `R_𝔭` a normal domain is open in `Spec(R)`. -/
@[stacks 0332]
theorem _root_.PrimeSpectrum.isOpen_setOf_isIntegrallyClosed_atPrime
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0)
    (hf' : IsIntegrallyClosed (Localization.Away f)) :
    IsOpen {p : PrimeSpectrum R | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)} := by
  have h : {p : PrimeSpectrum R | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)}ᶜ =
      ⋃ q ∈ associatedPrimes R (NormalizationQuotient R), PrimeSpectrum.zeroLocus (q : Set R) := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isIntegrallyClosed_atPrime_iff_notMem_support,
      not_not, Module.mem_support_iff_exists_annihilator, Set.mem_iUnion, exists_prop,
      associatedPrimes_eq_setOf_exists_mem_minimalPrimes_annihilator, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hm
      exact ⟨q, ⟨m, hq⟩, hqp⟩
    · rintro ⟨q, ⟨m, hq⟩, hqp⟩
      exact ⟨m, hq.1.2.trans hqp⟩
  rw [← isClosed_compl_iff, h]
  exact ((associatedPrimes.finite R (R ⧸ Ideal.span {f})).subset
    (associatedPrimes_normalizationQuotient_subset hf hf')).isClosed_biUnion
      fun q _ ↦ PrimeSpectrum.isClosed_zeroLocus _
