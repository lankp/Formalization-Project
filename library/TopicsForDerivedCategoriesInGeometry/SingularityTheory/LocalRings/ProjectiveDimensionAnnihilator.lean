/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Preliminaries.CommutativeAlgebra.Spectrum.FreeLocus
public import Preliminaries.MoreOnAlgebra.ProjectiveDimension.AssociatedPrime
public import Preliminaries.MoreOnAlgebra.Resolution.MinimalResolutionOfGenerators
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberMinimal

/-!
# The annihilator of a module of finite projective dimension

Let $R$ be a Noetherian local ring and $M$ a finite $R$-module of finite projective dimension.
Then the annihilator of $M$ is zero or contains a nonzerodivisor of $R$, and the alternating sum of
the Betti numbers of $M$ is not negative.

## Main results

* `Module.sum_neg_one_pow_mul_bettiNumber_eq_rankAtStalk`: the alternating sum of the Betti
  numbers of $M$ is the rank of $M_{\mathfrak p}$ at every associated prime $\mathfrak p$ of $R$.
* `Module.annihilator_eq_bot_or_exists_mem_nonZeroDivisors`: the annihilator of $M$ is zero or
  contains a nonzerodivisor.
* `Module.sum_neg_one_pow_mul_bettiNumber_nonneg_and_eq_zero_iff`: the alternating sum of the Betti
  numbers is not negative, and it is zero if and only if the annihilator of $M$ is not zero.

## Implementation notes

The localizations of $M$ and of its syzygies at the associated primes of $R$ are free, so ranks can
be counted along a minimal free resolution localized at such a prime.  If the annihilator is not
zero, then $M_{\mathfrak p} = 0$ for one associated prime, the alternating sum of the Betti
numbers is zero, and hence $M_{\mathfrak p} = 0$ for all of them; so the annihilator lies in no
associated prime of $R$, and prime avoidance gives an element of it outside all of them.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.2.7.

## Tags

projective dimension, annihilator, associated prime, nonzerodivisor, Betti number
-/

public section

open IsLocalRing CategoryTheory

universe u

namespace Module

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- The kernel of a surjection from a projective module onto a module of projective dimension at
most `n` has projective dimension at most `n`. -/
theorem projectiveDimension_ker_le {n : ℕ} {P M : Type u} [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup M] [Module R M] (f : P →ₗ[R] M)
    (hf : Function.Surjective f) (hM : Module.projectiveDimension R M ≤ n) :
    Module.projectiveDimension R (LinearMap.ker f) ≤ n := by
  have h₂ : HasProjectiveDimensionLT f.shortComplexKer.X₂ (n + 1) :=
    hasProjectiveDimensionLT_of_ge f.shortComplexKer.X₂ 1 (n + 1) (by lia)
  have h₃ : HasProjectiveDimensionLT f.shortComplexKer.X₃ (n + 1) :=
    (projectiveDimension_le_iff _ n).mp hM
  have h₃' : HasProjectiveDimensionLT f.shortComplexKer.X₃ (n + 1 + 1) :=
    hasProjectiveDimensionLT_of_ge f.shortComplexKer.X₃ (n + 1) (n + 1 + 1) (by lia)
  exact (projectiveDimension_le_iff _ n).mpr
    ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ (n + 1) h₂ h₃')

/-- Let $0 \to K \to F \to N \to 0$ be exact with `F` finite free and `N` finite of finite
projective dimension.  At an associated prime of the ring the rank of `F` is the sum of those of
`N` and `K`. -/
theorem finrank_eq_rankAtStalk_add_rankAtStalk_ker {F N : Type u} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : F →ₗ[R] N) (hf : Function.Surjective f) {n : ℕ}
    (hN : Module.projectiveDimension R N ≤ n) {p : PrimeSpectrum R}
    (hp : p.asIdeal ∈ associatedPrimes R R) :
    Module.finrank R F = rankAtStalk N p + rankAtStalk (LinearMap.ker f) p := by
  have : Nontrivial R := ⟨0, 1, fun h ↦ p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))⟩
  have hne : ∀ {x : WithBot ℕ∞}, x ≤ n → x ≠ ⊤ := fun h ↦
    ne_top_of_le_ne_top (fun h' ↦ ENat.natCast_ne_top n (WithBot.coe_injective h')) h
  have := free_localizedModule_of_mem_associatedPrimes N (hne hN) hp
  have := free_localizedModule_of_mem_associatedPrimes (LinearMap.ker f)
    (hne (projectiveDimension_ker_le f hf hN)) hp
  have hadd := rankAtStalk_eq_add_of_exact (LinearMap.ker f).subtype f
    (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map f) hf p
  rw [rankAtStalk_eq_finrank_of_free] at hadd
  exact hadd.trans (add_comm _ _)

/-- **Counting ranks.**  Let `P` be a resolution of a finite module `M` of finite projective
dimension by finite free modules, and $\mathfrak p$ an associated prime of the ring.  Then
$\sum_{i \le n} (-1)^i \operatorname{rank} P_i$ is the rank of $M_{\mathfrak p}$ up to the rank of
the image of $P_{n+1}$ in $P_n$. -/
theorem sum_neg_one_pow_mul_finrank_eq {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (P : ProjectiveResolution (ModuleCat.of R M))
    [∀ i, Module.Free R (P.complex.X i)] [∀ i, Module.Finite R (P.complex.X i)] {d : ℕ}
    (hM : Module.projectiveDimension R M ≤ d) {p : PrimeSpectrum R}
    (hp : p.asIdeal ∈ associatedPrimes R R) (n : ℕ) :
    Module.projectiveDimension R (LinearMap.range (P.complex.d (n + 1) n).hom) ≤ d ∧
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank R (P.complex.X i) =
      rankAtStalk M p +
        (-1) ^ n * rankAtStalk (LinearMap.range (P.complex.d (n + 1) n).hom) p := by
  induction n with
  | zero =>
    let ε : P.complex.X 0 →ₗ[R] M := (P.π.f 0).hom
    have hε : Function.Surjective ε := (ModuleCat.epi_iff_surjective _).mp inferInstance
    have hker : LinearMap.range (P.complex.d 1 0).hom = LinearMap.ker ε :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        P.exact₀).linearMap_ker_eq.symm
    rw [zero_add, hker]
    refine ⟨projectiveDimension_ker_le ε hε hM, ?_⟩
    simp [finrank_eq_rankAtStalk_add_rankAtStalk_ker ε hε hM hp]
  | succ n ih =>
    have hker : LinearMap.range (P.complex.d (n + 2) (n + 1)).hom =
        LinearMap.ker (P.complex.d (n + 1) n).hom.rangeRestrict := by
      rw [LinearMap.ker_rangeRestrict]
      exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (P.exact_succ n)).linearMap_ker_eq.symm
    have hsurj := (P.complex.d (n + 1) n).hom.surjective_rangeRestrict
    rw [hker, Finset.sum_range_succ, ih.2,
      finrank_eq_rankAtStalk_add_rankAtStalk_ker _ hsurj ih.1 hp]
    refine ⟨projectiveDimension_ker_le _ hsurj ih.1, ?_⟩
    push_cast
    ring

/-- The alternating sum of the Betti numbers of a finite module `M` of finite projective dimension
over a Noetherian local ring is the rank of $M_{\mathfrak p}$ at every associated prime
$\mathfrak p$ of the ring ([Avr98, Proposition 1.2.7, proof]). -/
theorem sum_neg_one_pow_mul_bettiNumber_eq_rankAtStalk [IsLocalRing R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (hM : Module.projectiveDimension R M ≤ n) {p : PrimeSpectrum R}
    (hp : p.asIdeal ∈ associatedPrimes R R) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * bettiNumber R M i = rankAtStalk M p := by
  obtain ⟨P, hP, hmin⟩ := exists_projectiveResolution_range_le_smul_top (R := R) M
  have hfree (i) : Module.Free R (P.complex.X i) := (hP i).1
  have hfin (i) : Module.Finite R (P.complex.X i) := (hP i).2
  have : HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1) :=
    (projectiveDimension_le_iff _ n).mp hM
  have h0 : Module.finrank R (P.complex.X (n + 1)) = 0 := by
    rw [← bettiNumber_eq_finrank_of_range_le_smul_top P hmin,
      bettiNumber_eq_zero_of_hasProjectiveDimensionLT le_rfl]
  have hsub : Subsingleton (P.complex.X (n + 1)) := Module.finrank_eq_zero_iff_of_free R _ |>.mp h0
  have hrange : rankAtStalk (LinearMap.range (P.complex.d (n + 1) n).hom) p = 0 := by
    have := (P.complex.d (n + 1) n).hom.surjective_rangeRestrict.subsingleton
    simp
  have h := (sum_neg_one_pow_mul_finrank_eq P hM hp n).2
  rw [hrange, Nat.cast_zero, mul_zero, add_zero] at h
  simpa only [bettiNumber_eq_finrank_of_range_le_smul_top P hmin] using h

/-- If the annihilator of a finite module `M` of finite projective dimension is not zero, then
`M` vanishes at some associated prime of the ring. -/
theorem exists_subsingleton_localizedModule_of_annihilator_ne_bot (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hM : Module.projectiveDimension R M ≠ ⊤)
    (hI : Module.annihilator R M ≠ ⊥) :
    ∃ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R R ∧
      Subsingleton (LocalizedModule p.asIdeal.primeCompl M) := by
  have : Nontrivial (Module.annihilator R M) := (Submodule.nontrivial_iff_ne_bot).mpr hI
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R (Module.annihilator R M)
  have hqR : q ∈ associatedPrimes R R :=
    associatedPrimes.subset_of_injective (Submodule.injective_subtype _) hq
  obtain ⟨hqp, x, hx⟩ := isAssociatedPrime_iff.mp hq
  have := free_localizedModule_of_mem_associatedPrimes M hM (p := q) hqR
  have ha : algebraMap R (Localization.AtPrime q) (x : R) ≠ 0 := by
    rw [ne_eq, IsLocalization.map_eq_zero_iff q.primeCompl]
    rintro ⟨s, hs⟩
    refine s.property ((SetLike.ext_iff.mp hx _).mpr ?_)
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact Subtype.ext (by simpa [mul_comm] using hs)
  refine ⟨⟨q, hqp⟩, hqR, not_nontrivial_iff_subsingleton.mp fun _ ↦
    ha (FaithfulSMul.eq_of_smul_eq_smul (α := LocalizedModule q.primeCompl M) fun m ↦ ?_)⟩
  induction m using LocalizedModule.induction_on with
  | h m s =>
    rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp x.property m,
      LocalizedModule.zero_mk, zero_smul]

/-- If the alternating sum of the Betti numbers of a finite module `M` of finite projective
dimension is zero, then the annihilator of `M` contains a nonzerodivisor of the ring. -/
theorem exists_mem_annihilator_mem_nonZeroDivisors_of_sum_eq_zero [IsLocalRing R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (hM : Module.projectiveDimension R M ≤ n)
    (h0 : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * bettiNumber R M i = 0) :
    ∃ r ∈ Module.annihilator R M, r ∈ nonZeroDivisors R := by
  have hM' : Module.projectiveDimension R M ≠ ⊤ :=
    (projectiveDimension_ne_top_iff _).mpr ⟨n, (projectiveDimension_le_iff _ n).mp hM⟩
  have hnot : ∀ q ∈ associatedPrimes R R, ¬ Module.annihilator R M ≤ q := by
    intro q hq hle
    have hqp : q.IsPrime := hq.isPrime
    have := free_localizedModule_of_mem_associatedPrimes M hM' (p := q) hq
    have hrank : rankAtStalk M ⟨q, hqp⟩ = 0 := by
      exact_mod_cast (sum_neg_one_pow_mul_bettiNumber_eq_rankAtStalk hM
        (p := ⟨q, hqp⟩) hq).symm.trans h0
    exact (Module.notMem_support_iff (p := ⟨q, hqp⟩)).mpr
      ((Module.finrank_eq_zero_iff_of_free (Localization.AtPrime q) _).mp hrank)
      (Module.mem_support_iff_of_finite.mpr hle)
  have hunion : ¬ ((Module.annihilator R M : Set R) ⊆ ⋃ q ∈ associatedPrimes R R, (q : Set R)) :=
    fun h ↦ by
      obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R R) ⊥ ⊥
        (fun q hq _ _ ↦ hq.isPrime)).mp h
      exact hnot q hq hle
  obtain ⟨a, ha, hau⟩ := Set.not_subset.mp hunion
  rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hau
  exact ⟨a, ha, Set.not_notMem.mp hau⟩

/-- If the annihilator of a finite module `M` of finite projective dimension is not zero, then the
alternating sum of the Betti numbers of `M` is zero. -/
theorem sum_neg_one_pow_mul_bettiNumber_eq_zero_of_annihilator_ne_bot [IsLocalRing R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (hM : Module.projectiveDimension R M ≤ n) (hI : Module.annihilator R M ≠ ⊥) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * bettiNumber R M i = 0 := by
  obtain ⟨p, hp, hsub⟩ := exists_subsingleton_localizedModule_of_annihilator_ne_bot M
    ((projectiveDimension_ne_top_iff _).mpr ⟨n, (projectiveDimension_le_iff _ n).mp hM⟩) hI
  rw [sum_neg_one_pow_mul_bettiNumber_eq_rankAtStalk hM hp]
  exact_mod_cast Module.finrank_zero_of_subsingleton

/-- **Proposition 1.2.7 (2)** ([Avr98]; Auslander–Buchsbaum): the annihilator of a finite module
$M$ of finite projective dimension over a Noetherian local ring $R$ is zero or contains a
nonzerodivisor.

Source statement: "If $M$ is a finite $R$-module with $\operatorname{pd}_R M < \infty$, then … (2)
$(0 :_R M) = 0$, or $(0 :_R M)$ contains a non-zero-divisor on $R$."

Here $(0 :_R M)$ is `Module.annihilator R M`. -/
@[paper Avr98 "1.2.7" "(2)"]
theorem annihilator_eq_bot_or_exists_mem_nonZeroDivisors [IsLocalRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.projectiveDimension R M ≠ ⊤) :
    Module.annihilator R M = ⊥ ∨ ∃ r ∈ Module.annihilator R M, r ∈ nonZeroDivisors R := by
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp hM
  have hn' := (projectiveDimension_le_iff _ n).mpr hn
  exact or_iff_not_imp_left.mpr fun hI ↦ exists_mem_annihilator_mem_nonZeroDivisors_of_sum_eq_zero
    hn' (sum_neg_one_pow_mul_bettiNumber_eq_zero_of_annihilator_ne_bot hn' hI)

/-- **Proposition 1.2.7 (3)** ([Avr98]; Auslander–Buchsbaum): the alternating sum of the Betti
numbers of a finite module $M$ of finite projective dimension over a Noetherian local ring $R$ is
not negative, and it is zero if and only if the annihilator of $M$ is not zero.

Source statement: "If $M$ is a finite $R$-module with $\operatorname{pd}_R M < \infty$, then … (3)
$\sum_{n \ge 0} (-1)^n \beta_n^R(M) \ge 0$, with equality if and only if $(0 :_R M) \ne 0$."

The sum is over $i \le n$ for a bound $n$ of the projective dimension; the later Betti numbers
vanish. -/
@[paper Avr98 "1.2.7" "(3)"]
theorem sum_neg_one_pow_mul_bettiNumber_nonneg_and_eq_zero_iff [IsLocalRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (hM : Module.projectiveDimension R M ≤ n) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * bettiNumber R M i ∧
      (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * bettiNumber R M i = 0 ↔
        Module.annihilator R M ≠ ⊥) := by
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R R
  refine ⟨?_, fun h ↦ ?_, sum_neg_one_pow_mul_bettiNumber_eq_zero_of_annihilator_ne_bot hM⟩
  · rw [sum_neg_one_pow_mul_bettiNumber_eq_rankAtStalk hM (p := ⟨q, hq.isPrime⟩) hq]
    exact Int.natCast_nonneg _
  · obtain ⟨r, hr, hr0⟩ := exists_mem_annihilator_mem_nonZeroDivisors_of_sum_eq_zero hM h
    rintro hbot
    rw [hbot, Submodule.mem_bot] at hr
    exact nonZeroDivisors.ne_zero hr0 hr

end Module
