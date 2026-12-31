/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Jacobson/Constructions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Jacobson rings and the sets `V(𝔭) ∩ D(f)`

## Main definitions

* `closureInterBasicOpen`: the subset `V(𝔭) ∩ D(f)` of `Spec R`.

## Main results

* `exists_isField_localization_of_not_isJacobsonRing`: if `R` is not Jacobson, there are a
  prime `𝔭` that is not maximal and `f ∉ 𝔭` with `V(𝔭) ∩ D(f) = {𝔭}` and `(R ⧸ 𝔭)_f` a field.
* `infinite_closureInterBasicOpen`: if `R` is Jacobson, `V(𝔭) ∩ D(f)` is infinite for every prime
  `𝔭` that is not maximal and `f ∉ 𝔭`.

## References

* [Stacks Project, Tag 034J](https://stacks.math.columbia.edu/tag/034J)
-/

@[expose] public section

add_to_stacks 00G6 "`R_f` is Jacobson"
  isJacobsonRing_localization

add_to_stacks 00G6 "the maximal ideals of `R_f`" IsLocalization.orderIsoOfMaximal

open PrimeSpectrum TopologicalSpace Topology

open PrimeSpectrum

/-- `V(p) ∩ D(f)` as a subset of `Spec(R)`: the set of primes `q` containing `p`
with `f ∉ q`. -/
def closureInterBasicOpen {R : Type*} [CommRing R] (p : PrimeSpectrum R) (f : R) :
    Set (PrimeSpectrum R) :=
  zeroLocus (p.asIdeal : Set R) ∩ (basicOpen f : Set (PrimeSpectrum R))

/-- For an ideal `I` and `g : R`, the image of `Spec((R⧸I)_ḡ) → Spec(R)` is `V(I) ∩ D(g)`. -/
theorem range_comap_quotient_localization_away {R : Type*} [CommRing R] (I : Ideal R) (g : R) :
    Set.range (comap ((algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I g))).comp
      (Ideal.Quotient.mk I))) = zeroLocus (I : Set R) ∩ ↑(basicOpen g) := by
  rw [comap_comp, Set.range_comp,
    localization_away_comap_range (Localization.Away (Ideal.Quotient.mk I g))
      (Ideal.Quotient.mk I g)]
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, mem_basicOpen, Set.mem_inter_iff, mem_zeroLocus]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · simpa only [SetLike.mem_coe, comap_asIdeal, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha] using y.asIdeal.zero_mem
    · simpa only [comap_asIdeal, Ideal.mem_comap] using hy
  · rintro ⟨hIx, hgx⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range (comap (Ideal.Quotient.mk I)) := by
      rwa [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, mem_zeroLocus,
        Ideal.mk_ker]
    exact ⟨y, by simpa only [comap_asIdeal, Ideal.mem_comap] using hgx, rfl⟩

/-- A nonempty `V(I) ∩ D(g)` contains a point `p` with `V(p) ∩ D(g) = {p}`: the image of a
closed point of `Spec((R⧸I)_ḡ)`. -/
theorem exists_closureInterBasicOpen_eq_singleton {R : Type*} [CommRing R] {I : Ideal R} {g : R}
    {q : PrimeSpectrum R} (hq : q ∈ zeroLocus (I : Set R) ∩ ↑(basicOpen g)) :
    ∃ p ∈ zeroLocus (I : Set R) ∩ ↑(basicOpen g), closureInterBasicOpen p g = {p} := by
  have hW := range_comap_quotient_localization_away I g
  set A := Localization.Away (Ideal.Quotient.mk I g)
  rw [← hW] at hq
  obtain ⟨y, -⟩ := hq
  have := y.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have hpW := hW ▸ Set.mem_range_self (f := comap _) (⟨m, hm.isPrime⟩ : PrimeSpectrum A)
  refine ⟨_, hpW, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨by rw [mem_zeroLocus], hpW.2⟩, ?_⟩⟩
  rintro r ⟨hrz, hrg⟩
  have hrW : r ∈ zeroLocus (I : Set R) ∩ ↑(basicOpen g) :=
    ⟨Set.Subset.trans hpW.1 hrz, hrg⟩
  rw [← hW] at hrW
  obtain ⟨S, rfl⟩ := hrW
  have hle : Ideal.comap (Ideal.Quotient.mk I) (Ideal.comap (algebraMap (R ⧸ I) A) m) ≤
      Ideal.comap (Ideal.Quotient.mk I) (Ideal.comap (algebraMap (R ⧸ I) A) S.asIdeal) := hrz
  rw [Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hle
  have hmS : m ≤ S.asIdeal := by
    rw [← IsLocalization.map_under (Submonoid.powers (Ideal.Quotient.mk I g)) A m,
      ← IsLocalization.map_under (Submonoid.powers (Ideal.Quotient.mk I g)) A S.asIdeal]
    exact Ideal.map_mono hle
  rw [show (⟨m, hm.isPrime⟩ : PrimeSpectrum A) = S from
    PrimeSpectrum.ext (hm.eq_of_le S.isPrime.ne_top hmS)]

/-- If `R` is not a Jacobson ring, then there are a prime `p` that is not maximal and `f ∉ p` with
`V(p) ∩ D(f) = {p}`. -/
theorem exists_closureInterBasicOpen_eq_singleton_of_not_isJacobsonRing {R : Type*} [CommRing R]
    (hR : ¬ IsJacobsonRing R) :
    ∃ (p : PrimeSpectrum R) (f : R),
      (¬ p.asIdeal.IsMaximal) ∧ (f ∉ p.asIdeal) ∧ (closureInterBasicOpen p f = {p}) := by
  rw [isJacobsonRing_iff_jacobsonSpace, jacobsonSpace_iff_locallyClosed] at hR
  push Not at hR
  obtain ⟨Z, ⟨q, hqZ⟩, ⟨U, C, hU, hC, rfl⟩, hZcp⟩ := hR
  obtain ⟨hqU, hqC⟩ := hqZ
  obtain ⟨s, rfl⟩ := isClosed_iff_zeroLocus _ |>.mp hC
  obtain ⟨_, ⟨g, rfl⟩, hqV, hVU⟩ :=
    (isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hqU hU
  rw [← zeroLocus_span] at hqC hZcp
  obtain ⟨p, hpW, hp⟩ := exists_closureInterBasicOpen_eq_singleton (I := Ideal.span s) ⟨hqC, hqV⟩
  refine ⟨p, g, fun hmax ↦ ?_, hpW.2, hp⟩
  refine (Set.eq_empty_iff_forall_notMem.mp hZcp p) ⟨⟨hVU hpW.2, hpW.1⟩, ?_⟩
  rwa [mem_closedPoints_iff, isClosed_singleton_iff_isMaximal]

/-- If `f ∉ p` and `V(p) ∩ D(f) = {p}`, then `(R/p)_f` is a field. -/
theorem isField_localization_of_closureInterBasicOpen_eq_singleton {R : Type*} [CommRing R]
    (p : PrimeSpectrum R) (f : R) (hf : f ∉ p.asIdeal) (hV : closureInterBasicOpen p f = {p}) :
    IsField (Localization.Away (Ideal.Quotient.mk p.asIdeal f)) := by
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsDomain (R ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
  have hfne : (Ideal.Quotient.mk p.asIdeal f) ≠ 0 := by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hf
  have : IsDomain (Localization.Away (Ideal.Quotient.mk p.asIdeal f)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hfne)
  have : Ring.KrullDimLE 0 (Localization.Away (Ideal.Quotient.mk p.asIdeal f)) := by
    set A := Localization.Away (Ideal.Quotient.mk p.asIdeal f)
    set φ : R →+* A := (algebraMap (R ⧸ p.asIdeal) A).comp (Ideal.Quotient.mk p.asIdeal)
    have hinj : Function.Injective (comap φ) := by
      rw [comap_comp]
      exact (comap_injective_of_surjective _ Ideal.Quotient.mk_surjective).comp
        (localization_comap_injective A (Submonoid.powers (Ideal.Quotient.mk p.asIdeal f)))
    have hrange : Set.range (comap φ) = closureInterBasicOpen p f :=
      range_comap_quotient_localization_away p.asIdeal f
    have hss : Subsingleton (PrimeSpectrum A) := by
      have hP : ∀ P : PrimeSpectrum A, comap φ P = p := fun P ↦ by
        have : comap φ P ∈ closureInterBasicOpen p f := hrange ▸ Set.mem_range_self P
        rwa [hV] at this
      exact ⟨fun P Q ↦ hinj ((hP P).trans (hP Q).symm)⟩
    exact Order.instKrullDimLEOfNatNatOfSubsingleton
  exact Ring.KrullDimLE.isField_of_isDomain

/-- If `R` is not a Jacobson ring, then there exist a prime ideal `p` and an element `f` such that
`p` is not maximal, `f ∉ p`, `V(p) ∩ D(f) = {p}`, and `(R/p)_f` is a field. -/
@[stacks 034J "(1)", ega "IV 10.4.5" "b) => a)"]
theorem exists_isField_localization_of_not_isJacobsonRing {R : Type*} [CommRing R]
    (hR : ¬ IsJacobsonRing R) :
    ∃ (p : PrimeSpectrum R) (f : R),
      (¬ p.asIdeal.IsMaximal) ∧
      (f ∉ p.asIdeal) ∧
      (closureInterBasicOpen p f = {p}) ∧
      IsField (Localization.Away (Ideal.Quotient.mk p.asIdeal f)) := by
  obtain ⟨p, f, hpmax, hf, hV⟩ := exists_closureInterBasicOpen_eq_singleton_of_not_isJacobsonRing hR
  exact ⟨p, f, hpmax, hf, hV, isField_localization_of_closureInterBasicOpen_eq_singleton p f hf hV⟩

/-- Let `R` be a Jacobson ring. If `f ∉ p` and `V(p) ∩ D(f) = {p}`, then `p` is maximal. -/
theorem isMaximal_of_closureInterBasicOpen_eq_singleton {R : Type*} [CommRing R]
    (hR : IsJacobsonRing R) (p : PrimeSpectrum R) (f : R)
    (hf : f ∉ p.asIdeal) (hV : closureInterBasicOpen p f = {p}) : p.asIdeal.IsMaximal := by
  have hlc : IsLocallyClosed (closureInterBasicOpen p f) := by
    unfold closureInterBasicOpen
    exact (isClosed_zeroLocus _).isLocallyClosed.inter (basicOpen f).isOpen.isLocallyClosed
  have hne : (closureInterBasicOpen p f).Nonempty :=
    ⟨p, by simp [closureInterBasicOpen, mem_zeroLocus, hf]⟩
  have hcp := jacobsonSpace_iff_locallyClosed.mp (isJacobsonRing_iff_jacobsonSpace.mp hR)
    (closureInterBasicOpen p f) hne hlc
  rw [hV] at hcp
  obtain ⟨_, rfl, hq⟩ := hcp
  rwa [mem_closedPoints_iff, isClosed_singleton_iff_isMaximal] at hq

private theorem exists_closureInterBasicOpen_mul_eq_singleton {R : Type*}
    [CommRing R] (p : PrimeSpectrum R) (f : R) (hf : f ∉ p.asIdeal)
    (hfin : (closureInterBasicOpen p f).Finite)
    (hmem : ∀ q : PrimeSpectrum R, ∀ h : R, q ∈ closureInterBasicOpen p h ↔ p.asIdeal ≤ q.asIdeal ∧
    h ∉ q.asIdeal) : ∃ g : R, g ∉ p.asIdeal ∧ closureInterBasicOpen p (f * g) = {p} := by
  have hSfin : (closureInterBasicOpen p f \ {p}).Finite := hfin.sdiff
  set S := hSfin.toFinset with hSdef
  have hSmem : ∀ q : PrimeSpectrum R, q ∈ S ↔ q ∈ closureInterBasicOpen p f ∧ q ≠ p := by
    intro q
    rw [hSdef, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff]
  have hnotle : ∀ q ∈ S, ¬ (q.asIdeal ≤ p.asIdeal) := by
    intro q hq hle
    obtain ⟨hqv, hqne⟩ := (hSmem q).1 hq
    obtain ⟨hpq, -⟩ := (hmem q f).1 hqv
    exact hqne (PrimeSpectrum.ext (le_antisymm hpq hle).symm)
  have hprodnotle : ¬ ((∏ q ∈ S, q.asIdeal) ≤ p.asIdeal) := by
    rw [p.isPrime.prod_le]
    rintro ⟨q, hq, hle⟩
    exact hnotle q hq hle
  obtain ⟨g, hgprod, hgnp⟩ := IsConcreteLE.not_le_iff_exists.mp hprodnotle
  refine ⟨g, hgnp, ?_⟩
  have hginq : ∀ q ∈ S, g ∈ q.asIdeal := fun q hq ↦
    (Ideal.prod_le_inf.trans (Finset.inf_le (f := fun i ↦ i.asIdeal) hq)) hgprod
  have hfgp : f * g ∉ p.asIdeal := p.isPrime.mul_notMem hf hgnp
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨(hmem p _).2 ⟨le_rfl, hfgp⟩, fun r hr ↦ ?_⟩
  obtain ⟨hpr, hfgr⟩ := (hmem r _).1 hr
  by_contra hrne
  have hrS : r ∈ S := by
    rw [hSmem, hmem]
    exact ⟨⟨hpr, fun h ↦ hfgr (r.asIdeal.mul_mem_right g h)⟩, hrne⟩
  exact hfgr (r.asIdeal.mul_mem_left f (hginq r hrS))

/-- If `f ∉ p` and `V(p) ∩ D(f)` is finite, then `V(p) ∩ D(f g) = {p}` for some `g ∉ p`. -/
theorem exists_closureInterBasicOpen_mul_eq_singleton_of_finite {R : Type*} [CommRing R]
    (p : PrimeSpectrum R) (f : R) (hf : f ∉ p.asIdeal) (hfin : (closureInterBasicOpen p f).Finite) :
    ∃ g : R, g ∉ p.asIdeal ∧ closureInterBasicOpen p (f * g) = {p} := by
  have hmem : ∀ q : PrimeSpectrum R, ∀ h : R,
      q ∈ closureInterBasicOpen p h ↔ p.asIdeal ≤ q.asIdeal ∧ h ∉ q.asIdeal := by
    intro q h
    rfl
  exact exists_closureInterBasicOpen_mul_eq_singleton p f hf hfin hmem

/-- If `R` is a Jacobson ring, then for every prime ideal `p` that is not maximal and every element
`f ∉ p`, the set `V(p) ∩ D(f)` is infinite. -/
@[stacks 034J "(2)", ega "IV 10.4.5" "a) => b)"]
theorem infinite_closureInterBasicOpen {R : Type*} [CommRing R]
    (hR : IsJacobsonRing R) (p : PrimeSpectrum R) (f : R)
    (hp : ¬ p.asIdeal.IsMaximal) (hf : f ∉ p.asIdeal) :
    (closureInterBasicOpen p f).Infinite := by
  intro hfin
  obtain ⟨g, hg, hsingle⟩ := exists_closureInterBasicOpen_mul_eq_singleton_of_finite p f hf hfin
  exact hp (isMaximal_of_closureInterBasicOpen_eq_singleton hR p (f * g)
    (p.isPrime.mul_notMem hf hg) hsingle)
