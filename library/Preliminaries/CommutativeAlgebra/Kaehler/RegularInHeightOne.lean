/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Preliminaries.CommutativeAlgebra.Kaehler.IntegralForms

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import SchemeTheory.Divisors.InvertiblePullbackFlat.HeightOneDVR

/-!
# Forms that are regular in height one

Let `R` be a domain over a field `k` with fraction field `K`.  A form of degree `d` of the field
`K` is regular in height one on `R` if it is a form of $R_q$ for every prime ideal `q` of height
one.

## Main definitions

* `KaehlerDifferential.IsRegularInHeightOne`: this property.

## Main results

* `KaehlerDifferential.IsRegularInHeightOne.of_isLocalization`,
  `KaehlerDifferential.IsRegularInHeightOne.of_ringEquiv`: localizations and isomorphic rings.
* `KaehlerDifferential.IsRegularInHeightOne.exists_pow_smul`: a form that is regular in height one
  on $R_f$ is so on `R` after the multiplication by a power of `f`.

## Tags

differential form, reflexive differential, prime ideal of height one
-/

@[expose] public section

universe u

namespace KaehlerDifferential

variable {k K R R' : Type u} [Field k] [Field K] [CommRing R] [CommRing R'] [Algebra k R]
  [Algebra k R'] [Algebra k K] [Algebra R K] [Algebra R' K] [IsScalarTower k R K]
  [IsScalarTower k R' K] {d : ℕ}

variable (k R) in
/-- A form `ω` of degree `d` of the field `K` is regular in height one on the ring `R` if it is a
form of the local ring $R_q$ for every prime ideal `q` of height one. -/
def IsRegularInHeightOne (ω : ⋀[K]^d Ω[K⁄k]) : Prop :=
  ∀ q : Ideal R, q.IsPrime → q.height = 1 → ∃ s ∉ q, s • ω ∈ integralForms k R K d

/-- Regularity in height one passes to localizations. -/
theorem IsRegularInHeightOne.of_isLocalization {ω : ⋀[K]^d Ω[K⁄k]}
    (h : IsRegularInHeightOne k R ω) [Algebra R R'] [IsScalarTower R R' K] (T : Submonoid R)
    [IsLocalization T R'] : IsRegularInHeightOne k R' ω := fun q hq hq1 ↦ by
  obtain ⟨s, hs, hsω⟩ := h (q.under R) inferInstance (by
    rw [← hq1, IsLocalization.height_under T q])
  refine ⟨algebraMap R R' s, hs, ?_⟩
  rw [algebraMap_smul]
  refine integralForms_mono k K d ?_ hsω
  rintro _ ⟨r, rfl⟩
  exact ⟨algebraMap R R' r, (IsScalarTower.algebraMap_apply R R' K r).symm⟩

/-- Regularity in height one passes to isomorphic rings. -/
theorem IsRegularInHeightOne.of_ringEquiv {ω : ⋀[K]^d Ω[K⁄k]} (h : IsRegularInHeightOne k R ω)
    (e : R ≃+* R') (he : ∀ r, algebraMap R' K (e r) = algebraMap R K r) :
    IsRegularInHeightOne k R' ω := fun q hq hq1 ↦ by
  obtain ⟨s, hs, hsω⟩ := h (q.comap e) (hq.comap e) (by rw [RingEquiv.height_comap, hq1])
  refine ⟨e s, hs, ?_⟩
  rw [← algebraMap_smul K, he, algebraMap_smul]
  exact integralForms_mono k K d (by rintro _ ⟨r, rfl⟩; exact ⟨e r, he r⟩) hsω

/-- Every form of the fraction field `K` of a domain `R` becomes a form of `R` after the
multiplication by a nonzero element of `R`. -/
theorem exists_smul_mem_integralForms [IsDomain R] [IsFractionRing R K] (ω : ⋀[K]^d Ω[K⁄k]) :
    ∃ s : R, s ≠ 0 ∧ s • ω ∈ integralForms k R K d := by
  have h : ω ∈ integralForms k K K d := by
    rw [integralForms_eq_span]
    have h := exteriorPower.ιMulti_span_of_span K d _ (span_range_derivation k K)
    refine (h.ge.trans (Submodule.span_mono ?_)) Submodule.mem_top
    rintro _ ⟨a, ha, rfl⟩
    choose c hc using fun i ↦ ha ⟨i, rfl⟩
    exact ⟨c, congrArg _ (funext hc)⟩
  obtain ⟨s, hs, h⟩ := (mem_integralForms_iff_exists_smul_mem k R K d (nonZeroDivisors R) K).1 h
  exact ⟨s, nonZeroDivisors.ne_zero hs, h⟩

omit [Algebra k R] in
/-- Let `s` and `f` be nonzero elements of a Noetherian domain.  For some `N`, the element `f ^ N`
is a multiple of `s` in the local ring at each prime ideal of height one that contains `f`. -/
private theorem exists_forall_mul_pow_mem_span [IsDomain R] [IsNoetherianRing R] {f s : R}
    (hf : f ≠ 0) (hs0 : s ≠ 0) : ∃ N : ℕ, ∀ q : Ideal R, q.IsPrime → q.height = 1 → f ∈ q →
      ∃ t ∉ q, t * f ^ N ∈ Ideal.span {s} := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {f})
  have key (p : Ideal R) (hp : p.IsPrime) (hp1 : p.height = 1) (hfp : f ∈ p) :
      ∃ n : ℕ, ∃ t ∉ p, t * f ^ n ∈ Ideal.span {s} := by
    by_cases hsp : s ∈ p
    · have hmin := Ideal.mem_minimalPrimes_span_singleton_of_height_eq_one hs0 hsp hp1
      have h1 := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime p)) hfp
      rw [← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p _
        hmin] at h1
      obtain ⟨n, hn⟩ := h1
      rw [← map_pow] at hn
      obtain ⟨t, ht, h⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl _ _ _).1 hn
      exact ⟨n, t, ht, h⟩
    · exact ⟨0, s, hsp, by simp⟩
  choose! n t ht hn using key
  refine ⟨hfin.toFinset.sup n, fun q hq hq1 hfq ↦ ⟨t q, ht q hq hq1 hfq, ?_⟩⟩
  have hle : n q ≤ hfin.toFinset.sup n := Finset.le_sup (hfin.mem_toFinset.2
    (Ideal.mem_minimalPrimes_span_singleton_of_height_eq_one hf hfq hq1))
  rw [← Nat.add_sub_cancel' hle, pow_add, ← mul_assoc]
  exact Ideal.mul_mem_right _ _ (hn q hq hq1 hfq)

/-- If a form is regular in height one on the localization $R_f$, then the condition holds at the
prime ideals of `R` that do not contain `f`. -/
theorem IsRegularInHeightOne.exists_smul_mem_of_notMem [Algebra R R'] [IsScalarTower k R R']
    [IsScalarTower R R' K] {f : R} [IsLocalization.Away f R'] {ω : ⋀[K]^d Ω[K⁄k]}
    (h : IsRegularInHeightOne k R' ω) {q : Ideal R} (hq : q.IsPrime) (hq1 : q.height = 1)
    (hfq : f ∉ q) : ∃ s ∉ q, s • ω ∈ integralForms k R K d := by
  have hd : Disjoint (Submonoid.powers f : Set R) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hfq (hq.mem_of_pow_mem m hm)
  have hu := IsLocalization.under_map_of_isPrime_disjoint (.powers f) R' hq hd
  obtain ⟨s', hs', hsω⟩ := h (q.map (algebraMap R R'))
    (IsLocalization.isPrime_of_isPrime_disjoint (.powers f) R' q hq hd) (by
      rw [← IsLocalization.height_under (.powers f), hu, hq1])
  obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj (.powers f) s'
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (mem_integralForms_iff_exists_smul_mem k R K d (.powers f) R').1 hsω
  refine ⟨f ^ j * a, fun hmem ↦ ?_, ?_⟩
  · have ha' := (hq.mem_or_mem hmem).resolve_left fun h ↦ hfq (hq.mem_of_pow_mem j h)
    have h1 := Ideal.mem_map_of_mem (algebraMap R R') ha'
    rw [← ha] at h1
    exact hs' ((Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units R' m)).1 h1)
  · have h3 : (a : R) • ω = (m : R) • s' • ω := by
      rw [← algebraMap_smul R' a, ← ha, mul_comm, mul_smul, algebraMap_smul]
    rw [mul_smul, h3, smul_comm (f ^ j)]
    exact Submodule.smul_mem _ _ hj

/-- If a form is regular in height one on the localization $R_f$ of a Noetherian domain `R`, then
its product with a power of `f` is regular in height one on `R`. -/
theorem IsRegularInHeightOne.exists_pow_smul [IsDomain R] [IsNoetherianRing R] [IsFractionRing R K]
    [Algebra R R'] [IsScalarTower k R R'] [IsScalarTower R R' K] {f : R} (hf : f ≠ 0)
    [IsLocalization.Away f R'] {ω : ⋀[K]^d Ω[K⁄k]} (h : IsRegularInHeightOne k R' ω) :
    ∃ n : ℕ, IsRegularInHeightOne k R (f ^ n • ω) := by
  obtain ⟨s, hs0, hs⟩ := exists_smul_mem_integralForms (k := k) (R := R) ω
  obtain ⟨N, hN⟩ := exists_forall_mul_pow_mem_span hf hs0
  refine ⟨N, fun q hq hq1 ↦ ?_⟩
  by_cases hfq : f ∈ q
  · obtain ⟨t, ht, h1⟩ := hN q hq hq1 hfq
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
    refine ⟨t, ht, ?_⟩
    rw [smul_smul, hc, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ hs
  · obtain ⟨t, ht, h1⟩ := h.exists_smul_mem_of_notMem hq hq1 hfq
    exact ⟨t, ht, smul_comm t (f ^ N) ω ▸ Submodule.smul_mem _ _ h1⟩

end KaehlerDifferential
