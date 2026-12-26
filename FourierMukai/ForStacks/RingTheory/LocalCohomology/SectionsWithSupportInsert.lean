/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.RingTheory.Noetherian.InjectiveModule
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import StacksFrontier.Algebra.Module.Matlis
public import StacksFrontier.RingTheory.LocalCohomology.SupportedSectionsProZero

/-!
# Sections with support when one prime is added to the support

Let `R` be a Noetherian ring, `T` a specialization stable subset of its spectrum and `p` a prime
outside `T` all of whose proper specializations are in `T`.  For an injective module `M`, the
quotient of the sections of `M` with support in `T ∪ {p}` by those with support in `T` is a module
over the localization `R_p` all of whose elements are annihilated by a power of `p`; it is the part
of `M` made of the injective hulls of `R/p`.

## Main results

* `Stacks.LocalCohomology.mem_sectionsWithSupportIn_of_smul_mem`: an element outside `p` acts
  injectively on the quotient.
* `Stacks.LocalCohomology.exists_smul_sub_mem_sectionsWithSupportIn`: it acts surjectively.
* `Stacks.LocalCohomology.exists_pow_smul_mem_sectionsWithSupportIn`: every element of the quotient
  is annihilated by a power of `p`.
* `Stacks.LocalCohomology.bijective_smul_of_isInjectiveHull_residueField`: an element outside `p`
  acts bijectively on an injective hull of the residue field at `p`.
* `Stacks.LocalCohomology.exists_mem_zeroLocus_sub_mem_sectionsWithSupportIn`: the quotient does
  not depend on `T`: it is the one for the closure of `p`.
* `Stacks.LocalCohomology.exists_mem_sectionsWithSupportIn_of_iUnion`: sections with support in a
  directed union.

## References

* [Nee92] A. Neeman, *The chromatic tower for `D(R)`*, Topology 31 (1992), Section 2.
* [Stacks Project, Tag 0EF4](https://stacks.math.columbia.edu/tag/0EF4)

## Tags

local cohomology, injective module, specialization stable
-/

public section

universe u v

namespace Stacks.LocalCohomology

variable {R : Type u} [CommRing R] {T : Set (PrimeSpectrum R)} {p : PrimeSpectrum R}

/-- If `s` is not in `p` and `s • x` has support in `T`, then an element `x` with support in
`T ∪ {p}` has support in `T`. -/
theorem mem_sectionsWithSupportIn_of_smul_mem {M : Type v} [AddCommGroup M] [Module R M]
    (hpT : p ∉ T) {s : R} (hs : s ∉ p.asIdeal) {x : M}
    (hx : x ∈ sectionsWithSupportIn R (insert p T) M)
    (hsx : s • x ∈ sectionsWithSupportIn R T M) : x ∈ sectionsWithSupportIn R T M := by
  rw [mem_sectionsWithSupportIn_iff] at hx hsx ⊢
  intro q hq
  refine (hx hq).resolve_left ?_
  rintro rfl
  refine hpT (hsx fun r hr ↦ (q.2.mem_or_mem (hq (?_ : r * s ∈ _))).resolve_right hs)
  exact (mul_smul r s x).trans hr

/-- Every element with support in `T ∪ {p}` is annihilated by a power of `p` modulo the elements
with support in `T`. -/
theorem exists_pow_smul_mem_sectionsWithSupportIn [IsNoetherianRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (hT : StableUnderSpecialization T) (hpT : p ∉ T) {x : M}
    (hx : x ∈ sectionsWithSupportIn R (insert p T) M) :
    ∃ n : ℕ, ∀ a ∈ p.asIdeal ^ n, a • x ∈ sectionsWithSupportIn R T M := by
  rw [mem_sectionsWithSupportIn_iff] at hx
  let J : Ideal R := ((Ideal.torsionOf R M x).map
    (algebraMap R (Localization.AtPrime p.asIdeal))).comap (algebraMap R _)
  have hJ (a : R) : a ∈ J ↔ ∃ s ∈ p.asIdeal.primeCompl, s * a ∈ Ideal.torsionOf R M x :=
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl _ _ a
  have hrad : p.asIdeal ≤ J.radical := fun a ha ↦ by
    by_contra hJa
    obtain ⟨q, hq, hJq, hd⟩ := Ideal.exists_le_prime_disjoint
      (Ideal.torsionOf R M x) (p.asIdeal.primeCompl ⊔ Submonoid.powers a)
      (Set.disjoint_left.2 fun r hr hr' ↦ by
        obtain ⟨s, hs, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hr'
        exact hJa ⟨n, (hJ _).2 ⟨s, hs, hr⟩⟩)
    have hqp : q ≤ p.asIdeal := fun r hr ↦ by
      by_contra h
      exact Set.disjoint_left.1 hd hr (Submonoid.mem_sup_left h)
    rcases hx (a := ⟨q, hq⟩) hJq with h | h
    · exact Set.disjoint_left.1 hd (show a ∈ q from (congrArg PrimeSpectrum.asIdeal h).ge ha)
        (Submonoid.mem_sup_right (Submonoid.mem_powers a))
    · exact hpT (hT ((PrimeSpectrum.le_iff_specializes (⟨q, hq⟩ : PrimeSpectrum R) p).1 hqp) h)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨n, fun a ha ↦ (mem_sectionsWithSupportIn_iff _ _ _ _).2 fun q hq ↦ ?_⟩
  obtain ⟨s, hs, hsa⟩ := (hJ a).1 (hn ha)
  refine (hx fun r hr ↦ hq (?_ : r • a • x = 0)).resolve_left ?_
  · rw [smul_comm, show r • x = 0 from hr, smul_zero]
  · rintro rfl
    exact hs (hq ((mul_smul s a x).symm.trans hsa))

/-- For an injective module over a Noetherian ring, an element outside `p` acts surjectively on the
sections with support in `T ∪ {p}` modulo those with support in `T`. -/
theorem exists_smul_sub_mem_sectionsWithSupportIn [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [CategoryTheory.Injective M]
    (hT' : StableUnderSpecialization (insert p T)) (hpT : p ∉ T) {s : R} (hs : s ∉ p.asIdeal)
    {x : M} (hx : x ∈ sectionsWithSupportIn R (insert p T) M) :
    ∃ y ∈ sectionsWithSupportIn R (insert p T) M,
      s • y - x ∈ sectionsWithSupportIn R T M := by
  obtain ⟨k, y, h⟩ := Module.Injective.exists_pow_smul_smul_sub_eq_zero _
    (injective_sectionsWithSupportIn.{u, u} (insert p T) hT' M) s ⟨x, hx⟩
  refine ⟨y.1, y.2, mem_sectionsWithSupportIn_of_smul_mem hpT (s := s ^ k)
    (fun h ↦ hs (p.2.mem_of_pow_mem _ h)) (sub_mem (Submodule.smul_mem _ _ y.2) hx) ?_⟩
  rw [show s ^ k • (s • y.1 - x) = 0 from congrArg Subtype.val h]
  exact zero_mem _

/-- An element outside `p` acts bijectively on an injective hull of the residue field at `p`, over a
Noetherian ring. -/
theorem bijective_smul_of_isInjectiveHull_residueField [IsNoetherianRing R] (p : Ideal R)
    [hp : p.IsPrime] (K E : ModuleCat.{u} R) (e : K ≃ₗ[R] p.ResidueField) (i : K ⟶ E)
    [CategoryTheory.Mono i] (hE : Module.IsInjectiveHull i) {s : R} (hs : s ∉ p) :
    Function.Bijective fun x : E ↦ s • x := by
  let q : PrimeSpectrum R := ⟨p, hp⟩
  let T : Set (PrimeSpectrum R) := PrimeSpectrum.zeroLocus p \ {q}
  have hqT : q ∉ T := fun h ↦ h.2 rfl
  have hq : insert q T = PrimeSpectrum.zeroLocus p :=
    Set.insert_sdiff_self_of_mem ((PrimeSpectrum.mem_zeroLocus q (p : Set R)).2 fun _ h ↦ h)
  have hT' : StableUnderSpecialization (insert q T) :=
    hq ▸ (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization
  have h0 := sectionsWithSupportIn_eq_bot_of_isInjectiveHull_residueField p K E e i hE T hqT
  have h1 := sectionsWithSupportIn_eq_top_of_isInjectiveHull_residueField p K E e i hE _ hT'
    (Set.mem_insert q T)
  have := hE.1
  refine ⟨(injective_iff_map_eq_zero (LinearMap.lsmul R E s)).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hx' := mem_sectionsWithSupportIn_of_smul_mem hqT hs (h1 ▸ Submodule.mem_top : x ∈ _)
      (by rw [show s • x = 0 from hx]; exact zero_mem _)
    exact (Submodule.mem_bot R).1 (h0 ▸ hx')
  · obtain ⟨y, -, hy⟩ := exists_smul_sub_mem_sectionsWithSupportIn E hT' hqT hs
      (h1 ▸ Submodule.mem_top : x ∈ _)
    exact ⟨y, sub_eq_zero.1 ((Submodule.mem_bot R).1 (h0 ▸ hy))⟩

/-- If `s ^ k • x = 0` and `x` has support in `T`, then `x` has support in the primes of `T` that
contain `s`. -/
theorem mem_sectionsWithSupportIn_inter_of_pow_smul_eq_zero {M : Type v} [AddCommGroup M]
    [Module R M] {s : R} {k : ℕ} {x : M} (hx : x ∈ sectionsWithSupportIn R T M)
    (h : s ^ k • x = 0) : x ∈ sectionsWithSupportIn R (T ∩ PrimeSpectrum.zeroLocus {s}) M := by
  rw [mem_sectionsWithSupportIn_iff] at hx ⊢
  exact Set.subset_inter hx fun q hq ↦ by
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact q.2.mem_of_pow_mem k (hq h)

/-- An element with support in the primes that contain `s` is annihilated by a power of `s`. -/
theorem exists_pow_smul_eq_zero_of_mem_sectionsWithSupportIn {M : Type v} [AddCommGroup M]
    [Module R M] {s : R} {x : M}
    (hx : x ∈ sectionsWithSupportIn R (PrimeSpectrum.zeroLocus {s}) M) :
    ∃ k : ℕ, s ^ k • x = 0 := by
  rw [mem_sectionsWithSupportIn_iff, ← PrimeSpectrum.zeroLocus_span {s},
    PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hx
  exact hx (Ideal.mem_span_singleton_self s)

/-- For an injective module over a Noetherian ring, every section with support in `T` is a multiple
of `s` modulo the sections with support in the primes of `T` that contain `s`. -/
theorem exists_smul_sub_mem_sectionsWithSupportIn_inter [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [CategoryTheory.Injective M] (hT : StableUnderSpecialization T) (s : R)
    {x : M} (hx : x ∈ sectionsWithSupportIn R T M) :
    ∃ y ∈ sectionsWithSupportIn R T M,
      s • y - x ∈ sectionsWithSupportIn R (T ∩ PrimeSpectrum.zeroLocus {s}) M := by
  obtain ⟨k, y, h⟩ := Module.Injective.exists_pow_smul_smul_sub_eq_zero _
    (injective_sectionsWithSupportIn.{u, u} T hT M) s ⟨x, hx⟩
  exact ⟨y.1, y.2, mem_sectionsWithSupportIn_inter_of_pow_smul_eq_zero
    (sub_mem (Submodule.smul_mem _ _ y.2) hx) (congrArg Subtype.val h)⟩

/-- If `x` has support in `T` and `s • x` has support in the primes of `T` that contain `s`, then so
has `x`. -/
theorem mem_sectionsWithSupportIn_inter_of_smul_mem {M : Type v} [AddCommGroup M] [Module R M]
    {s : R} {x : M} (hx : x ∈ sectionsWithSupportIn R T M)
    (h : s • x ∈ sectionsWithSupportIn R (T ∩ PrimeSpectrum.zeroLocus {s}) M) :
    x ∈ sectionsWithSupportIn R (T ∩ PrimeSpectrum.zeroLocus {s}) M := by
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_of_mem_sectionsWithSupportIn
    ((mem_sectionsWithSupportIn_iff _ _ _ _).2
      (((mem_sectionsWithSupportIn_iff _ _ _ _).1 h).trans Set.inter_subset_right))
  exact mem_sectionsWithSupportIn_inter_of_pow_smul_eq_zero (k := k + 1) hx
    (by rw [pow_succ, mul_smul, hk])

/-- If the elements of a finitely generated ideal `I` multiply `x` into the sections with support in
`T` and `p` is not in `T`, then `s • I • x = 0` for some `s` outside `p`. -/
theorem exists_smul_eq_zero_of_fg {M : Type v} [AddCommGroup M] [Module R M] (hpT : p ∉ T)
    {I : Ideal R} (hI : I.FG) {x : M} (hx : ∀ a ∈ I, a • x ∈ sectionsWithSupportIn R T M) :
    ∃ s ∉ p.asIdeal, ∀ a ∈ I, s • a • x = 0 := by
  classical
  obtain ⟨F, rfl⟩ := hI
  have h (a : F) : ∃ s ∉ p.asIdeal, s • a.1 • x = 0 :=
    exists_smul_eq_zero_of_mem_sectionsWithSupportIn (hx a (Ideal.subset_span a.2)) hpT
  choose s hs h0 using h
  refine ⟨∏ a : F, s a, fun hp ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, -, ha⟩ := p.2.prod_mem_iff.1 hp
    exact hs a ha
  · refine Submodule.span_induction (fun a ha ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ ?_)
      (fun r a _ ha ↦ ?_) ha
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨a, ha⟩ : F)), mul_smul, h0, smul_zero]
    · rw [add_smul, smul_add, ha, hb, add_zero]
    · rw [smul_assoc, smul_comm, ha, smul_zero]

/-- **The part at `p` does not depend on the support**: for an injective module over a Noetherian
ring, every element with support in `T ∪ {p}` differs from one with support in the closure of `p`
by an element with support in `T`. -/
theorem exists_mem_zeroLocus_sub_mem_sectionsWithSupportIn [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [CategoryTheory.Injective M] (hT : StableUnderSpecialization T)
    (hpT : p ∉ T) (hT' : StableUnderSpecialization (insert p T)) {x : M}
    (hx : x ∈ sectionsWithSupportIn R (insert p T) M) :
    ∃ y ∈ sectionsWithSupportIn R (PrimeSpectrum.zeroLocus p.asIdeal) M,
      x - y ∈ sectionsWithSupportIn R T M := by
  obtain ⟨n, hn⟩ := exists_pow_smul_mem_sectionsWithSupportIn hT hpT hx
  obtain ⟨s, hs, hsn⟩ := exists_smul_eq_zero_of_fg hpT (IsNoetherian.noetherian (p.asIdeal ^ n)) hn
  have hsx : s • x ∈ sectionsWithSupportIn R (PrimeSpectrum.zeroLocus p.asIdeal) M := by
    refine (mem_sectionsWithSupportIn_iff _ _ _ _).2 fun q hq ↦ ?_
    refine Ideal.IsPrime.le_of_pow_le (n := n) (hP := q.2) fun a ha ↦ hq ?_
    exact (smul_comm a s x).trans (hsn a ha)
  have hV : StableUnderSpecialization (PrimeSpectrum.zeroLocus (p.asIdeal : Set R)) :=
    (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization
  obtain ⟨k, y, h⟩ := Module.Injective.exists_pow_smul_smul_sub_eq_zero _
    (injective_sectionsWithSupportIn.{u, u} _ hV M) s ⟨s • x, hsx⟩
  have hy : y.1 ∈ sectionsWithSupportIn R (insert p T) M := by
    refine (mem_sectionsWithSupportIn_iff _ _ _ _).2
      (((mem_sectionsWithSupportIn_iff _ _ _ _).1 y.2).trans fun q hq ↦ ?_)
    exact hT' ((PrimeSpectrum.le_iff_specializes p q).1 hq) (Set.mem_insert _ _)
  refine ⟨y.1, y.2, mem_sectionsWithSupportIn_of_smul_mem hpT (s := s ^ (k + 1))
    (fun h ↦ hs (p.2.mem_of_pow_mem _ h)) (sub_mem hx hy) ?_⟩
  have h' : s ^ k • (s • y.1 - s • x) = 0 := congrArg Subtype.val h
  rw [pow_succ, mul_smul, ← neg_sub, smul_neg, smul_neg, smul_sub s, h', neg_zero]
  exact zero_mem _

/-- An element with support in a directed union of specialization stable subsets has support in one
of them. -/
theorem exists_mem_sectionsWithSupportIn_of_iUnion [IsNoetherianRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {ι : Type*} [Nonempty ι] (T : ι → Set (PrimeSpectrum R))
    (hT : ∀ i, StableUnderSpecialization (T i)) (hd : Directed (· ⊆ ·) T) {x : M}
    (hx : x ∈ sectionsWithSupportIn R (⋃ i, T i) M) : ∃ i, x ∈ sectionsWithSupportIn R (T i) M := by
  simp_rw [mem_sectionsWithSupportIn_iff] at hx ⊢
  let I := Ideal.torsionOf R M x
  have hfin : Finite I.minimalPrimes := I.finite_minimalPrimes_of_isNoetherianRing R
  choose i hi using fun q : I.minimalPrimes ↦
    Set.mem_iUnion.1 (hx (a := ⟨q.1, q.2.1.1⟩) q.2.1.2)
  obtain ⟨j, hj⟩ := hd.finite_le i
  refine ⟨j, fun q hq ↦ ?_⟩
  obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := q.asIdeal) hq
  exact hT j ((PrimeSpectrum.le_iff_specializes (⟨q', hq'.1.1⟩ : PrimeSpectrum R) q).1 hle)
    (hj ⟨q', hq'⟩ (hi ⟨q', hq'⟩))

end Stacks.LocalCohomology
