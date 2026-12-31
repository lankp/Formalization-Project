/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Weakly associated primes

A prime is *weakly associated* to `M` if it is minimal over the annihilator of an element of `M`.

## Main definitions

* `IsWeaklyAssociatedPrime`, `weaklyAssociatedPrimes`: weakly associated primes and their set.
* `weakAss`: the same set in `PrimeSpectrum R`.
* `localizationComap`: the map `Spec(S⁻¹R) → Spec(R)`.

## Main results

* `isWeaklyAssociatedPrime_iff_localization`: `p` is weakly associated to `M` if and only if `p R_p`
  is weakly associated to `M_p`.
* `weakAss_localizedModule_eq_image`, `weakAss_inter_image_eq_weakAss_localizedModule`: the weakly
  associated primes of a localization `S⁻¹M`.
* `weaklyAssociatedPrimes_eq_minimalPrimes`: the weakly associated primes of a reduced ring are its
  minimal primes.

## References

* [Stacks Project, Tag 0547](https://stacks.math.columbia.edu/tag/0547)
* [Stacks Project, Tag 05C9](https://stacks.math.columbia.edu/tag/05C9)
* [Stacks Project, Tag 0EMA](https://stacks.math.columbia.edu/tag/0EMA)
-/

@[expose] public section

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- A prime is *weakly associated* to `M` if it is minimal among the primes that contain the
annihilator of some element of `M`. -/
@[stacks 0547 "predicate"]
def IsWeaklyAssociatedPrime (I : Ideal R) : Prop :=
  ∃ m : M, I ∈ Ideal.minimalPrimes (R ∙ m).annihilator

/-- The set of weakly associated primes of `M` (over `R`). -/
@[stacks 0547 "set"]
def weaklyAssociatedPrimes : Set (Ideal R) :=
  {I | IsWeaklyAssociatedPrime R M I}

/-- A weakly associated prime is a prime ideal. -/
theorem IsWeaklyAssociatedPrime.isPrime {I : Ideal R} (h : IsWeaklyAssociatedPrime R M I) :
    I.IsPrime :=
  h.choose_spec.left.left

/-! ### Localization at a prime -/

/-- In a local ring `S` with maximal ideal `m`, `m` is weakly associated to an `S`-module `N` iff
there is an element `t ∈ N` whose annihilator has radical equal to `m`. -/
theorem isWeaklyAssociatedPrime_maximalIdeal_iff_exists_radical_eq
    {S : Type*} [CommRing S] [IsLocalRing S]
    {N : Type*} [AddCommGroup N] [Module S N] :
    IsWeaklyAssociatedPrime S N (IsLocalRing.maximalIdeal S) ↔
      ∃ t : N, (S ∙ t).annihilator.radical = IsLocalRing.maximalIdeal S := by
  have hmp : (IsLocalRing.maximalIdeal S).IsPrime := (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  constructor
  · rintro ⟨t, ⟨-, hIm⟩, hmin⟩
    refine ⟨t, le_antisymm ((Ideal.radical_mono hIm).trans_eq hmp.radical) ?_⟩
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun J ⟨hIJ, hJ⟩ ↦ hmin ⟨hJ, hIJ⟩ (IsLocalRing.le_maximalIdeal hJ.ne_top)
  · rintro ⟨t, ht⟩
    exact ⟨t, ⟨hmp, ht ▸ Ideal.le_radical⟩, fun q ⟨hq, hIq⟩ _ ↦
      (ht.symm.trans_le (Ideal.radical_mono hIq)).trans_eq hq.radical⟩

/-- The annihilator of `f m` in a localized module is the extension of the annihilator of `m`. -/
private lemma annihilator_span_singleton_eq_map {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (U : Submonoid R) [IsLocalization U S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N)
    [IsLocalizedModule U f] (m : M) :
    (S ∙ f m).annihilator = (R ∙ m).annihilator.map (algebraMap R S) := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
  · obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj U x
    rw [Submodule.mem_annihilator_span_singleton] at hx
    have h : f (a • m) = 0 := by
      rw [map_smul, ← algebraMap_smul S, ← hs, mul_comm, mul_smul, hx, smul_zero]
    obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff U f).1 h
    refine (IsLocalization.mem_map_algebraMap_iff U S).2 ⟨(⟨u * a, ?_⟩, u * s), ?_⟩
    · rw [Submodule.mem_annihilator_span_singleton, mul_smul]
      exact hu
    · simp only [Submonoid.coe_mul, map_mul, ← hs]
      ring
  · rw [Submodule.mem_annihilator_span_singleton] at ha
    rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, algebraMap_smul, ← map_smul, ha,
      map_zero]

/-- Weak association is preserved and reflected by localization:  for a prime `q` of a
localization `S` of `R`, the prime `q` is weakly associated to the localized module exactly when
its contraction is weakly associated to the original one. -/
theorem isWeaklyAssociatedPrime_iff_comap
    {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (U : Submonoid R) [IsLocalization U S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) [IsLocalizedModule U f]
    (q : Ideal S) :
    IsWeaklyAssociatedPrime S N q ↔
      IsWeaklyAssociatedPrime R M (Ideal.comap (algebraMap R S) q) := by
  have h (m : M) : q ∈ (S ∙ f m).annihilator.minimalPrimes ↔
      q.comap (algebraMap R S) ∈ (R ∙ m).annihilator.minimalPrimes := by
    simp [annihilator_span_singleton_eq_map U, IsLocalization.minimalPrimes_map U S]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨f m, (h m).2 hm⟩⟩
  obtain ⟨⟨m, s⟩, hsm⟩ := IsLocalizedModule.surj U f n
  refine ⟨m, (h m).1 ?_⟩
  have : f m = algebraMap R S s • n := (algebraMap_smul S (s : R) n).symm ▸ hsm.symm
  rwa [this, Submodule.span_singleton_smul_eq (IsLocalization.map_units S s)]

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `p` is weakly associated to `M` iff `p R_p` is weakly associated to `M_p`. -/
theorem isWeaklyAssociatedPrime_iff_localization (p : Ideal R) [p.IsPrime] :
    IsWeaklyAssociatedPrime R M p ↔
      IsWeaklyAssociatedPrime (Localization.AtPrime p) (LocalizedModule.AtPrime p M)
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
  rw [isWeaklyAssociatedPrime_iff_comap p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M),
    show (IsLocalRing.maximalIdeal (Localization.AtPrime p)).comap (algebraMap R _) = p from
      Localization.AtPrime.under_maximalIdeal]

open Submodule Ideal

/-! ### Localization at a submonoid -/

/-- For an `S`-module `M` and an `R`-algebra `S`, the annihilator of `m ∈ M` over `R` is the
contraction of its annihilator over `S`. -/
theorem annihilator_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M : Type*} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] (m : M) :
    (R ∙ m).annihilator = Ideal.comap (algebraMap R S) (S ∙ m).annihilator := by
  ext r
  rw [Submodule.mem_annihilator_span_singleton, Ideal.mem_comap,
    Submodule.mem_annihilator_span_singleton, IsScalarTower.algebraMap_smul]

/-- The set of the points of `Spec R` that are weakly associated to `M`. -/
def weakAss (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Set (PrimeSpectrum R) :=
  {p | IsWeaklyAssociatedPrime R M p.asIdeal}

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable (S : Submonoid R)

/-- The map `Spec(S⁻¹R) → Spec(R)`. -/
noncomputable abbrev localizationComap : PrimeSpectrum (Localization S) → PrimeSpectrum R :=
  PrimeSpectrum.comap (algebraMap R (Localization S))

/-- The `R`-annihilator of an element `x` of `S⁻¹M` is the contraction (under `R → S⁻¹R`) of its
`S⁻¹R`-annihilator. -/
theorem annihilator_span_singleton_eq_comap_localization (x : LocalizedModule S M) :
    (Submodule.span R {x}).annihilator =
      ((Submodule.span (Localization S) {x}).annihilator).comap
        (algebraMap R (Localization S)) :=
  annihilator_comap x

/-- The minimal primes of the `R`-annihilator of `x : S⁻¹M` are exactly the contractions of the
minimal primes of its `S⁻¹R`-annihilator. -/
theorem minimalPrimes_annihilator_localizedModule (x : LocalizedModule S M) :
    (Submodule.span R {x}).annihilator.minimalPrimes =
      Ideal.comap (algebraMap R (Localization S)) ''
        (Submodule.span (Localization S) {x}).annihilator.minimalPrimes := by
  rw [annihilator_span_singleton_eq_comap_localization]
  exact IsLocalization.minimalPrimes_comap S _ _

/-- `f` annihilates `mk m s` iff some multiple of `f` by an element of `S` annihilates `m`. -/
theorem mem_annihilator_span_mk (m : M) (s : S) (f : R) :
    f ∈ (Submodule.span R {LocalizedModule.mk m s}).annihilator ↔
      ∃ u : S, ((u : R) * f) • m = 0 := by
  rw [Submodule.mem_annihilator_span_singleton, LocalizedModule.smul'_mk,
    ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u * s, ?_⟩
    simpa [Submonoid.smul_def, smul_smul, mul_assoc] using hu
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    simp only [smul_zero, Submonoid.smul_def, smul_smul]
    rw [show ((↑u : R) * (↑s * f)) = ↑s * (↑u * f) by ring, mul_smul, hu, smul_zero]

/-- For a prime `p` disjoint from `S`, containing `Ann_R(mk m s)` is equivalent to containing
`Ann_R(m)`. -/
theorem annihilator_span_mk_le_iff (m : M) (s : S) (p : Ideal R) [hp' : p.IsPrime]
    (hp : Disjoint (S : Set R) (p : Set R)) :
    (Submodule.span R {LocalizedModule.mk m s}).annihilator ≤ p ↔
      (Submodule.span R {m}).annihilator ≤ p := by
  refine ⟨fun h f hf ↦ h ((mem_annihilator_span_mk S m s f).mpr
    ⟨1, by simpa using (Submodule.mem_annihilator_span_singleton m f).mp hf⟩), fun h f hf ↦ ?_⟩
  obtain ⟨u, hu⟩ := (mem_annihilator_span_mk S m s f).mp hf
  exact (hp'.mem_or_mem (h ((Submodule.mem_annihilator_span_singleton m _).mpr hu))).resolve_left
    (Set.disjoint_left.mp hp u.property)

/-- The weakly associated primes of `S⁻¹M` over `R` are the images of those over `S⁻¹R`. -/
@[stacks 05C9 "(1)"]
theorem weakAss_localizedModule_eq_image :
    weakAss R (LocalizedModule S M) =
      localizationComap S '' (weakAss (Localization S) (LocalizedModule S M)) := by
  ext p
  simp only [weakAss, IsWeaklyAssociatedPrime, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    replace hx : p.asIdeal ∈ (Submodule.span R {x}).annihilator.minimalPrimes := hx
    rw [minimalPrimes_annihilator_localizedModule] at hx
    obtain ⟨q, hq, hqp⟩ := hx
    exact ⟨⟨q, hq.left.left⟩, ⟨x, hq⟩, PrimeSpectrum.ext hqp⟩
  · rintro ⟨q, ⟨x, hx⟩, rfl⟩
    refine ⟨x, ?_⟩
    change (localizationComap S q).asIdeal ∈
      (Submodule.span R {x}).annihilator.minimalPrimes
    rw [minimalPrimes_annihilator_localizedModule]
    exact ⟨q.asIdeal, hx, rfl⟩

/-- The `R`-annihilator of `m` is contained in the `R`-annihilator of `mk m s`. -/
theorem annihilator_span_le_annihilator_span_mk (m : M) (s : S) :
    (Submodule.span R {m}).annihilator ≤
      (Submodule.span R {LocalizedModule.mk m s}).annihilator := by
  intro f hf
  rw [Submodule.mem_annihilator_span_singleton] at hf ⊢
  rw [LocalizedModule.smul'_mk, hf, LocalizedModule.zero_mk]

/-- The weakly associated primes of `S⁻¹M` over `R` are those of `M` in the image of
`Spec(S⁻¹R)`. -/
@[stacks 05C9 "(2)"]
theorem weakAss_inter_image_eq_weakAss_localizedModule :
    {p ∈ weakAss R M | p ∈ Set.range (localizationComap S)} =
      weakAss R (LocalizedModule S M) := by
  rw [PrimeSpectrum.localization_comap_range (Localization S) S]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨m, hm⟩, hdisj : Disjoint (S : Set R) p.asIdeal⟩
    refine ⟨LocalizedModule.mk m 1,
      ⟨p.isPrime, (annihilator_span_mk_le_iff S m 1 p.asIdeal hdisj).mpr hm.left.right⟩,
      fun q hq hqp ↦ hm.right
        ⟨hq.left, (annihilator_span_le_annihilator_span_mk S m 1).trans hq.right⟩ hqp⟩
  · intro hp
    have hdisj : Disjoint (S : Set R) p.asIdeal := by
      simpa [PrimeSpectrum.localization_comap_range (Localization S) S] using
        Set.image_subset_range _ _ ((weakAss_localizedModule_eq_image S).subset hp)
    refine ⟨?_, hdisj⟩
    obtain ⟨x, hx⟩ := hp
    induction x using LocalizedModule.induction_on with
    | _ m s =>
      refine ⟨m, ⟨p.isPrime, (annihilator_span_mk_le_iff S m s p.asIdeal hdisj).mp hx.left.right⟩,
        fun q hq hqp ↦ hx.right ⟨hq.left, ?_⟩ hqp⟩
      have := hq.left
      exact (annihilator_span_mk_le_iff S m s q
        (Set.disjoint_left.mpr fun a ha haq ↦ Set.disjoint_left.mp hdisj ha (hqp haq))).mpr hq.right

/-! ### Reduced rings -/

variable {R : Type*} [CommRing R]

/-- For a reduced commutative ring `R`, the weakly associated primes of `R` are exactly the minimal
primes of `R`. -/
@[stacks 0EMA]
theorem weaklyAssociatedPrimes_eq_minimalPrimes [IsReduced R] :
    weaklyAssociatedPrimes R R = minimalPrimes R := by
  ext p
  refine ⟨fun ⟨m, hp⟩ ↦ ?_, fun hp ↦ ⟨1, ⟨hp.1.1, fun f hf ↦ ?_⟩,
    fun q hq hqp ↦ hp.2 ⟨hq.1, bot_le⟩ hqp⟩⟩
  · have hmp : m ∉ p := fun hm ↦ by
      obtain ⟨y, hy, hmy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hm
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hy hmy
      refine hy (IsReduced.eq_zero _ ⟨2, ?_⟩)
      linear_combination y * hmy
    refine ⟨⟨hp.1.1, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
    obtain ⟨q0, hq0min, hq0q⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := q) bot_le
    have hq0 : q0.IsPrime := hq0min.1.1
    refine le_trans (hp.2 ⟨hq0, fun f hf ↦ ?_⟩ (hq0q.trans hqp)) hq0q
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hf
    exact (hq0.mem_or_mem (hf ▸ q0.zero_mem)).resolve_right fun hh ↦ hmp (hqp (hq0q hh))
  · rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_one] at hf
    simp [hf]
