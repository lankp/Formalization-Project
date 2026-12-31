/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseTrivialize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAlgebra
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalRing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An étale algebra that is an isomorphism after localization

## Main results

* `DCAG.EtaleCohomology.exists_notMem_forall_dvd_bijective_awayMap_algebraMap_of_etale_pair`: a
  finite étale algebra with one prime over `p'`, whose residue field is purely inseparable, is an
  isomorphism after localization of the base at an element outside `p'`.

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

namespace DCAG.EtaleCohomology

section AwayPair

/-- Let `E` be étale over `P`, and let `F = P[1/x]` and `D = E[1/y]`. If `D` is an `F`-algebra over
`P`, then it is étale. -/
theorem etale_of_isLocalizationAway_pair {P E F D : Type*} [CommRing P] [CommRing E] [CommRing F]
    [CommRing D] [Algebra P E] [Algebra P F] [Algebra P D] [Algebra E D] [Algebra F D]
    [IsScalarTower P E D] [IsScalarTower P F D] [Algebra.Etale P E]
    (x : P) [IsLocalization.Away x F] (y : E) [IsLocalization.Away y D] :
    Algebra.Etale F D :=
  have : Algebra.Etale P F := Algebra.Etale.of_isLocalizationAway x
  have : Algebra.Etale E D := Algebra.Etale.of_isLocalizationAway y
  have : Algebra.Etale P D := Algebra.Etale.comp P E D
  Algebra.Etale.of_restrictScalars (R := P) (A := F) (B := D)

/-- A formally unramified algebra is unramified at every prime. -/
theorem isUnramifiedAt_of_formallyUnramified (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] (q : Ideal S) [q.IsPrime] :
    Algebra.IsUnramifiedAt R q :=
  Algebra.FormallyUnramified.comp R S (Localization.AtPrime q)

/-- If `D` is finite over `A'`, then it is finite over an `A'`-algebra between them. -/
theorem moduleFinite_of_moduleFinite_base (A' F D : Type*) [CommRing A'] [CommRing F] [CommRing D]
    [Algebra A' F] [Algebra A' D] [Algebra F D] [IsScalarTower A' F D] [Module.Finite A' D] :
    Module.Finite F D :=
  Module.Finite.of_restrictScalars_finite A' F D

/-- If `D` has at most one prime over `p'`, then a prime of `D` is the only one over its preimage in
an algebra between them. -/
private theorem primesOver_eq_singleton_of_forall_eq {A' F D : Type*} [CommRing A'] [CommRing F]
    [CommRing D] [Algebra A' F] [Algebra A' D] [Algebra F D] [IsScalarTower A' F D]
    (p' : Ideal A')
    (huniq : ∀ q₁ q₂ : Ideal D, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      q₁ = q₂)
    (t : Ideal F) [t.LiesOver p'] (s : Ideal D) [s.IsPrime] [s.LiesOver t] :
    t.primesOver D = {s} := by
  have hs : s.LiesOver p' := Ideal.LiesOver.trans s t p'
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨‹s.IsPrime›, ‹s.LiesOver t›⟩, fun q hq ↦ ?_⟩
  have hq₁ : q.IsPrime := hq.1
  have hq₂ : q.LiesOver t := hq.2
  exact huniq q s hq₁ ‹s.IsPrime› (Ideal.LiesOver.trans q t p') hs

section AwayPrimes

/-- If a prime does not contain `x`, then it contains no power of `x`. -/
theorem disjoint_powers_of_notMem {R : Type*} [CommRing R] (x : R) (q : Ideal R) [q.IsPrime]
    (hx : x ∉ q) : Disjoint ((Submonoid.powers x : Submonoid R) : Set R) (q : Set R) := by
  rw [Set.disjoint_left]
  rintro y ⟨k, rfl⟩ hy
  exact hx (‹q.IsPrime›.mem_of_pow_mem k hy)

/-- The preimage in `R` of a prime of `R[1/x]` does not contain `x`. -/
theorem notMem_under_of_isLocalizationAway {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : R) [IsLocalization.Away x S] (u : Ideal S) [u.IsPrime] : x ∉ u.under R := by
  intro hmem
  rw [Ideal.under_def, Ideal.mem_comap] at hmem
  exact ‹u.IsPrime›.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.Away.algebraMap_isUnit x))

/-- If the prime `q` does not contain `x`, then it generates a prime of `R[1/x]`. -/
theorem isPrime_map_algebraMap_of_notMem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : R) [IsLocalization.Away x S] (q : Ideal R) [q.IsPrime] (hx : x ∉ q) :
    (q.map (algebraMap R S)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) S q ‹q.IsPrime›
    (disjoint_powers_of_notMem x q hx)

/-- If the prime `q` does not contain `x`, then `q R[1/x] ∩ R = q`. -/
theorem under_map_algebraMap_of_notMem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : R) [IsLocalization.Away x S] (q : Ideal R) [q.IsPrime] (hx : x ∉ q) :
    (q.map (algebraMap R S)).under R = q :=
  IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) S ‹q.IsPrime›
    (disjoint_powers_of_notMem x q hx)

/-- If the prime `q` lies over `p'` and does not contain `x`, then `q R[1/x]` lies over `p'`. -/
theorem liesOver_map_algebraMap_of_notMem {A' R S : Type*} [CommRing A'] [CommRing R] [CommRing S]
    [Algebra A' R] [Algebra A' S] [Algebra R S] [IsScalarTower A' R S]
    (x : R) [IsLocalization.Away x S] (p' : Ideal A') (q : Ideal R) [q.IsPrime] [q.LiesOver p']
    (hx : x ∉ q) : (q.map (algebraMap R S)).LiesOver p' := by
  refine ⟨?_⟩
  rw [Ideal.under_def, IsScalarTower.algebraMap_eq A' R S, ← Ideal.comap_comap,
    show Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) q) = q from
      under_map_algebraMap_of_notMem x q hx]
  exact q.over_def p'

/-- If `R` has at most one prime over `p'` that does not contain `x`, then `R[1/x]` has at most one
over `p'`. -/
theorem forall_eq_of_forall_eq_away {A' R S : Type*} [CommRing A'] [CommRing R] [CommRing S]
    [Algebra A' R] [Algebra A' S] [Algebra R S] [IsScalarTower A' R S]
    (x : R) [IsLocalization.Away x S] (p' : Ideal A')
    (huniq : ∀ q₁ q₂ : Ideal R, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      x ∉ q₁ → x ∉ q₂ → q₁ = q₂) :
    ∀ u₁ u₂ : Ideal S, u₁.IsPrime → u₂.IsPrime → u₁.LiesOver p' → u₂.LiesOver p' → u₁ = u₂ := by
  intro u₁ u₂ h₁ h₂ ho₁ ho₂
  have key : u₁.under R = u₂.under R :=
    huniq _ _ (h₁.comap _) (h₂.comap _)
      (liesOver_comap (IsScalarTower.toAlgHom A' R S) p' u₁)
      (liesOver_comap (IsScalarTower.toAlgHom A' R S) p' u₂)
      (notMem_under_of_isLocalizationAway x u₁) (notMem_under_of_isLocalizationAway x u₂)
  rw [← IsLocalization.map_under (Submonoid.powers x) S u₁,
    ← IsLocalization.map_under (Submonoid.powers x) S u₂, key]

/-- If `q` is the only prime of `R` over `p'` that does not contain `x`, then `q R[1/x]` is the only
prime of `R[1/x]` over `p'`. -/
theorem forall_eq_map_of_forall_eq_away {A' R S : Type*} [CommRing A'] [CommRing R] [CommRing S]
    [Algebra A' R] [Algebra A' S] [Algebra R S] [IsScalarTower A' R S]
    (x : R) [IsLocalization.Away x S] (p' : Ideal A')
    (huniq : ∀ q₁ q₂ : Ideal R, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      x ∉ q₁ → x ∉ q₂ → q₁ = q₂)
    (q : Ideal R) [q.IsPrime] [q.LiesOver p'] (hx : x ∉ q) :
    ∀ u : Ideal S, u.IsPrime → u.LiesOver p' → u = q.map (algebraMap R S) := by
  intro u hu huo
  have : (q.map (algebraMap R S)).IsPrime := isPrime_map_algebraMap_of_notMem x q hx
  have : (q.map (algebraMap R S)).LiesOver p' :=
    liesOver_map_algebraMap_of_notMem x p' q hx
  exact forall_eq_of_forall_eq_away x p' huniq u _ hu ‹_› huo ‹_›

end AwayPrimes

end AwayPair

section PushDown

/-- Let `F` be finite over `A'`, and let `r ∈ F` lie in no prime over `p'`. Then the radical of
`(r)` contains some `a ∉ p'`. -/
theorem exists_notMem_mem_radical_span_of_forall_notMem {A' F : Type*} [CommRing A'] [CommRing F]
    [Algebra A' F] [Module.Finite A' F] (p' : Ideal A') [p'.IsPrime] (r : F)
    (h : ∀ u : Ideal F, u.IsPrime → u.LiesOver p' → r ∉ u) :
    ∃ a ∉ p', algebraMap A' F a ∈ (Ideal.span {r}).radical := by
  have hint : (algebraMap A' F).IsIntegral := Algebra.IsIntegral.isIntegral
  have hclosed : IsClosed (PrimeSpectrum.comap (algebraMap A' F) ''
      PrimeSpectrum.zeroLocus (Ideal.span {r})) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A' F) hint _
      (PrimeSpectrum.isClosed_zeroLocus _)
  have hmem : (⟨p', ‹p'.IsPrime›⟩ : PrimeSpectrum A') ∈
      (PrimeSpectrum.comap (algebraMap A' F) ''
        PrimeSpectrum.zeroLocus (Ideal.span {r}))ᶜ := by
    rintro ⟨u, hu, heq⟩
    have hr : r ∈ u.asIdeal := hu (Ideal.mem_span_singleton_self r)
    have : u.asIdeal.LiesOver p' := ⟨(congrArg PrimeSpectrum.asIdeal heq).symm⟩
    exact h u.asIdeal u.2 this hr
  obtain ⟨-, ⟨a, rfl⟩, ha, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem
      hclosed.isOpen_compl
  refine ⟨a, ha, ?_⟩
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  refine (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun u hu ↦ ?_
  by_contra hmem'
  exact hsub (by simpa [PrimeSpectrum.mem_basicOpen] using hmem') ⟨u, hu, rfl⟩

/-- Let `F` be finite over `A'` with only one prime `t` over `p'`. If `r ∉ t`, then the radical of
`(r)` contains some `a ∉ p'`. -/
private theorem exists_notMem_mem_radical_span_of_unique_prime {A' F : Type*} [CommRing A']
    [CommRing F] [Algebra A' F] [Module.Finite A' F] (p' : Ideal A') [p'.IsPrime]
    (t : Ideal F)
    (huniq : ∀ u : Ideal F, u.IsPrime → u.LiesOver p' → u = t)
    {r : F} (hr : r ∉ t) :
    ∃ a ∉ p', algebraMap A' F a ∈ (Ideal.span {r}).radical :=
  exists_notMem_mem_radical_span_of_forall_notMem p' r fun u hu huo ↦ by
    rwa [huniq u hu huo]

/-- If `v` is in the radical of `(z)` and a unit in `T`, then `z` is a unit in `T`. -/
private theorem isUnit_of_mem_radical_span_aux {F T : Type*} [CommRing F] [CommRing T]
    [Algebra F T] {z v : F} (hv : v ∈ (Ideal.span {z}).radical)
    (hu : IsUnit (algebraMap F T v)) :
    IsUnit (algebraMap F T z) := by
  obtain ⟨m, hm⟩ := hv
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hm
  have hpow : IsUnit (algebraMap F T (v ^ m)) := by simpa only [map_pow] using hu.pow m
  rw [← hw, map_mul] at hpow
  exact isUnit_of_mul_isUnit_right hpow

/-- If `v` is in the radical of `(z)` and a unit in `T`, then `z` is a unit in `T`. -/
theorem isUnit_of_mem_radical_span_of_isUnit {F T : Type*} [CommRing F] [CommRing T]
    [Algebra F T] {z v : F} (hv : v ∈ (Ideal.span {z}).radical)
    (hu : IsUnit (algebraMap F T v)) :
    IsUnit (algebraMap F T z) :=
  isUnit_of_mem_radical_span_aux hv hu

end PushDown

section LocalRingHom

/-- Let `S` be finite over `R`, with `q` the only prime over `p`. If `R_p ⟶ S_q` is surjective, then
every `x ∈ S` has a multiple by some `b ∈ R` with `b ∉ p` in the image of `R`. -/
theorem exists_algebraMap_eq_mul_of_localRingHom_surjective
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : Ideal R} [p.IsPrime]
    {q : Ideal S} [q.IsPrime] (hq : p.primesOver S = {q}) [Module.Finite R S] [q.LiesOver p]
    (H : Function.Surjective (Localization.localRingHom p q (algebraMap R S) (q.over_def p)))
    (x : S) : ∃ a, ∃ b ∉ p, algebraMap R S a = x * algebraMap R S b := by
  have := (IsLocalization.mk'_surjective p.primeCompl).exists.mp (H (algebraMap _ _ x))
  simp only [Localization.localRingHom_mk', Prod.exists, Subtype.exists,
    Ideal.mem_primeCompl_iff, IsLocalization.mk'_eq_iff_eq_mul, exists_prop, ← map_mul,
    IsLocalization.eq_iff_exists q.primeCompl] at this
  obtain ⟨a, b, hbp, c, hcq, hc⟩ := this
  obtain ⟨d, hd, e, he⟩ :=
    Ideal.exists_notMem_dvd_algebraMap_of_primesOver_eq_singleton hq _ hcq
  exact ⟨d * a, d * b, ‹p.IsPrime›.mul_notMem hd hbp, by grind⟩

open Finset in
/-- Let `S` be finite over `R`, with `q` the only prime over `p`. If `R_p ⟶ S_q` is surjective, then
so is `R[1/r] ⟶ S[1/r]` for some `r ∉ p`. -/
theorem exists_notMem_surjective_awayMap_of_localRingHom_surjective
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : Ideal R} [p.IsPrime]
    {q : Ideal S} [q.IsPrime] (hq : p.primesOver S = {q}) [Module.Finite R S] [q.LiesOver p]
    (H : Function.Surjective (Localization.localRingHom p q (algebraMap R S) (q.over_def p))) :
    ∃ r ∉ p, Function.Surjective (Localization.awayMap (algebraMap R S) r) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  choose a b hbp e using exists_algebraMap_eq_mul_of_localRingHom_surjective hq H
  refine ⟨∏ i ∈ s, b i, prod_mem (S := p.primeCompl) fun _ _ ↦ hbp _, ?_⟩
  rw [Localization.awayMap_surjective_iff]
  intro x
  have hx : x ∈ Algebra.adjoin R (↑s : Set S) := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
      refine ⟨(∏ i ∈ s.erase z, b i) * a z, 1, ?_⟩
      rw [pow_one, map_mul, e z, ← Finset.prod_erase_mul s b (Finset.mem_coe.mp hz), map_mul]
      ring
  | algebraMap z => exact ⟨z, 0, by simp⟩
  | add u v _ _ ihu ihv =>
      obtain ⟨y₁, m₁, h₁⟩ := ihu
      obtain ⟨y₂, m₂, h₂⟩ := ihv
      refine ⟨(∏ i ∈ s, b i) ^ m₂ * y₁ + (∏ i ∈ s, b i) ^ m₁ * y₂, m₁ + m₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂, pow_add]
      ring
  | mul u v _ _ ihu ihv =>
      obtain ⟨y₁, m₁, h₁⟩ := ihu
      obtain ⟨y₂, m₂, h₂⟩ := ihv
      refine ⟨y₁ * y₂, m₁ + m₂, ?_⟩
      rw [map_mul, h₁, h₂, pow_add]
      ring

end LocalRingHom

section AwayFlat

/-- The structure map of `awayAlgebra` is `Localization.awayMap`. -/
theorem algebraMap_away_eq_awayMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (a : R) :
    algebraMap (Localization.Away a) (Localization.Away (algebraMap R S a)) =
      Localization.awayMap (algebraMap R S) a := by
  refine IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [← IsScalarTower.algebraMap_apply R (Localization.Away a)
      (Localization.Away (algebraMap R S a)),
    IsScalarTower.algebraMap_apply R S (Localization.Away (algebraMap R S a))]
  exact (IsLocalization.map_eq _ _).symm

/-- If `S` is flat over `R`, then `S[1/a]` is flat over `R[1/a]`. -/
theorem flat_away_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (a : R) :
    Module.Flat (Localization.Away a) (Localization.Away (algebraMap R S a)) := by
  rw [Module.flat_iff_of_isLocalization (Localization.Away a) (Submonoid.powers a)
    (Localization.Away (algebraMap R S a))]
  infer_instance

/-- If `S` is flat over `R` and `Spec S[1/a] ⟶ Spec R[1/a]` is surjective, then `R[1/a] ⟶ S[1/a]` is
injective. -/
@[sga "1 IV 2.6" "(ii)"]
theorem injective_awayMap_of_surjective_comap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (a : R)
    (h : Function.Surjective
      (PrimeSpectrum.comap (Localization.awayMap (algebraMap R S) a))) :
    Function.Injective (Localization.awayMap (algebraMap R S) a) := by
  have halg := algebraMap_away_eq_awayMap (R := R) (S := S) a
  have := flat_away_of_flat (R := R) (S := S) a
  have hff : Module.FaithfullyFlat (Localization.Away a)
      (Localization.Away (algebraMap R S a)) :=
    Module.FaithfullyFlat.of_comap_surjective (by rwa [halg])
  have hinj := FaithfulSMul.algebraMap_injective (Localization.Away a)
    (Localization.Away (algebraMap R S a))
  rwa [halg] at hinj

end AwayFlat

section PerIndex

/-- The image of the spectrum of an étale algebra is open. -/
theorem isOpen_range_comap_of_etale (F D : Type*) [CommRing F] [CommRing D] [Algebra F D]
    [Algebra.Etale F D] :
    IsOpen (Set.range (PrimeSpectrum.comap (algebraMap F D))) :=
  (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := F) (S := D)).isOpen_range

/-- If the image of `Spec D ⟶ Spec F` contains `D(z)` and `z` is a unit in `F[1/w]`, then
`Spec D[1/w] ⟶ Spec F[1/w]` is surjective. -/
theorem surjective_comap_awayMap_of_basicOpen_subset {F D : Type*} [CommRing F] [CommRing D]
    [Algebra F D] (z w : F)
    (hsub : (PrimeSpectrum.basicOpen z : Set (PrimeSpectrum F)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap F D)))
    (hunit : IsUnit (algebraMap F (Localization.Away w) z)) :
    Function.Surjective (PrimeSpectrum.comap (Localization.awayMap (algebraMap F D) w)) := by
  intro q₁
  have hwu : w ∉ (PrimeSpectrum.comap (algebraMap F (Localization.Away w)) q₁).asIdeal := by
    have hr : PrimeSpectrum.comap (algebraMap F (Localization.Away w)) q₁ ∈
        Set.range (PrimeSpectrum.comap (algebraMap F (Localization.Away w))) := ⟨q₁, rfl⟩
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away w) w] at hr
  have hzu : z ∉ (PrimeSpectrum.comap (algebraMap F (Localization.Away w)) q₁).asIdeal :=
    fun hmem ↦ q₁.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  obtain ⟨q, hq⟩ := hsub hzu
  have hwq : algebraMap F D w ∉ q.asIdeal := by
    intro hmem
    apply hwu
    rwa [← hq]
  have hqrange : q ∈ Set.range (PrimeSpectrum.comap (algebraMap D (Localization.Away
      (algebraMap F D w)))) := by
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away (algebraMap F D w))
      (algebraMap F D w)]
  obtain ⟨q₂, hq₂⟩ := hqrange
  refine ⟨q₂, PrimeSpectrum.localization_comap_injective (Localization.Away w)
    (Submonoid.powers w) ?_⟩
  have hsquare : (Localization.awayMap (algebraMap F D) w).comp
      (algebraMap F (Localization.Away w)) =
      (algebraMap D (Localization.Away (algebraMap F D w))).comp (algebraMap F D) :=
    IsLocalization.map_comp _
  rw [← PrimeSpectrum.comap_comp_apply, hsquare, PrimeSpectrum.comap_comp_apply, hq₂, hq]

/-- Let `S` be flat over `R` such that `R[1/r] ⟶ S[1/r]` is surjective and the image of `Spec S`
contains `D(z)`. If `r` divides `W`, and an element of the radical of `(z)` divides `W`, then
`R[1/W] ⟶ S[1/W]` is bijective. -/
theorem bijective_awayMap_of_dvd_of_basicOpen_subset {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {r z v W : R}
    (hrW : r ∣ W) (hvW : v ∣ W) (hv : v ∈ (Ideal.span {z}).radical)
    (hsub : (PrimeSpectrum.basicOpen z : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap R S)))
    (hrsurj : Function.Surjective (Localization.awayMap (algebraMap R S) r)) :
    Function.Bijective (Localization.awayMap (algebraMap R S) W) := by
  have hunit : IsUnit (algebraMap R (Localization.Away W) v) := by
    obtain ⟨c, rfl⟩ := hvW
    have h2 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (v * c)) (v * c)
    rw [map_mul] at h2
    exact isUnit_of_mul_isUnit_left h2
  exact ⟨injective_awayMap_of_surjective_comap W
      (surjective_comap_awayMap_of_basicOpen_subset z W hsub
        (isUnit_of_mem_radical_span_of_isUnit hv hunit)),
    Localization.awayMap_surjective_of_dvd _ hrW hrsurj⟩

/-- Let `E` be étale over `P`, and let `F = P[1/x]` and `D = E[1/y]`, with `F` finite over `A'` and
`D` finite over `F`. Let `t` be the only prime of `F` over `p'`, and let `s` be the only prime of
`D` over `p'`, with residue field purely inseparable over `κ(p')`. Then `F[1/a] ⟶ D[1/a]` is
bijective for some `a ∉ p'` and its multiples. -/
theorem exists_notMem_forall_dvd_bijective_awayMap_algebraMap_of_etale_pair
    {A' P E F D : Type*} [CommRing A'] [CommRing P] [CommRing E] [CommRing F] [CommRing D]
    [Algebra A' F] [Algebra A' D]
    [Algebra P E] [Algebra P F] [Algebra P D] [Algebra E D] [Algebra F D]
    [IsScalarTower P E D] [IsScalarTower P F D] [IsScalarTower A' F D]
    [Algebra.Etale P E] [Module.Finite F D] [Module.Finite A' F]
    (p' : Ideal A') [p'.IsPrime]
    (x : P) [IsLocalization.Away x F] (y : E) [IsLocalization.Away y D]
    (t : Ideal F) [t.IsPrime] [t.LiesOver p'] (s : Ideal D) [s.IsPrime] [s.LiesOver t]
    [s.LiesOver p']
    [Algebra (Localization.AtPrime p') (Localization.AtPrime t)]
    [IsScalarTower A' (Localization.AtPrime p') (Localization.AtPrime t)]
    [Algebra (Localization.AtPrime t) (Localization.AtPrime s)]
    [IsScalarTower F (Localization.AtPrime t) (Localization.AtPrime s)]
    [Algebra (Localization.AtPrime p') (Localization.AtPrime s)]
    [IsScalarTower A' (Localization.AtPrime p') (Localization.AtPrime s)]
    (huniqF : ∀ u : Ideal F, u.IsPrime → u.LiesOver p' → u = t)
    (huniq : ∀ q₁ q₂ : Ideal D, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      q₁ = q₂)
    (hres : IsPurelyInseparable p'.ResidueField s.ResidueField) :
    ∃ a ∉ p', ∀ a' : A', a ∣ a' → Function.Bijective
      (Localization.awayMap (algebraMap F D) (algebraMap A' F a')) := by
  have hEt : Algebra.Etale F D := etale_of_isLocalizationAway_pair x y
  have hunr : Algebra.IsUnramifiedAt F s := isUnramifiedAt_of_formallyUnramified F D s
  have hq : t.primesOver D = {s} := primesOver_eq_singleton_of_forall_eq p' huniq t s
  obtain ⟨r, hrt, hrsurj⟩ := exists_notMem_surjective_awayMap_of_localRingHom_surjective hq
    (Localization.localRingHom_surjective_of_primesOver_eq_singleton hq
      (bijective_algebraMap_residueField_of_isPurelyInseparable p' t s hres).2)
  obtain ⟨a₁, ha₁, hrad₁⟩ := exists_notMem_mem_radical_span_of_unique_prime p' t huniqF hrt
  obtain ⟨z, hzt, hsub⟩ :=
    exists_notMem_basicOpen_subset_range_comap (R := F) (S := D) (t := t) (s := s)
      (isOpen_range_comap_of_etale F D)
  obtain ⟨a₂, ha₂, hrad₂⟩ := exists_notMem_mem_radical_span_of_unique_prime p' t huniqF hzt
  obtain ⟨m, hm⟩ := hrad₁
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hm
  refine ⟨a₁ ^ m * a₂, fun hmem ↦ ?_, ?_⟩
  · rcases ‹p'.IsPrime›.mem_or_mem hmem with h | h
    · exact ha₁ (‹p'.IsPrime›.mem_of_pow_mem m h)
    · exact ha₂ h
  · rintro a' ⟨k, rfl⟩
    refine bijective_awayMap_of_dvd_of_basicOpen_subset (r := r) (z := z)
      (v := algebraMap A' F a₂) ⟨u * (algebraMap A' F a₂ * algebraMap A' F k), ?_⟩
      ⟨algebraMap A' F a₁ ^ m * algebraMap A' F k, ?_⟩ hrad₂ hsub hrsurj
    · simp only [map_mul, map_pow]
      rw [← hu]
      ring
    · simp only [map_mul, map_pow]
      ring

end PerIndex

end DCAG.EtaleCohomology
