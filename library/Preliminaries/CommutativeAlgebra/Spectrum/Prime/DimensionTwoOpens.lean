/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/DimensionTwoOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance

/-!
# Open subsets of the spectrum of a Noetherian local domain

## Main results

* `PrimeSpectrum.infinite_of_two_le_ringKrullDim`: a nonempty open subset of the spectrum of a
  Noetherian local domain of dimension at least `2` is infinite.

## References

* [StackProject 02IG](https://stacks.math.columbia.edu/tag/02IG)
-/

@[expose] public section

namespace DCAG.Spectrum.InfiniteOpens

open IsLocalRing

/-- Krull's principal ideal theorem in a Noetherian domain: a prime `p` containing a nonzero
element `x` is minimal over `(x)` if and only if it has height one. See also [EGA, IV 5.2.5]. -/
private theorem mem_minimalPrimes_span_singleton_iff_height_eq_one {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsDomain R] {x : R} (hx : x ≠ 0) {p : Ideal R} [p.IsPrime]
    (hxp : x ∈ p) : p ∈ (Ideal.span {x}).minimalPrimes ↔ p.height = 1 := by
  have : (Ideal.span {x}).IsPrincipal := ⟨x, rfl⟩
  have hle : Ideal.span {x} ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hxp
  have h1 : 1 ≤ (Ideal.span {x}).height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx)
  exact ⟨fun hp ↦ le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp)
      (h1.trans (Ideal.height_mono hle)),
    fun hp1 ↦ Ideal.mem_minimalPrimes_of_height_le hle (hp1 ▸ h1)⟩

/-- A Noetherian domain with a prime of height at least two has infinitely many primes of height
one: prime avoidance produces a nonzero `y` in the given prime lying outside any finite list of
them, and a minimal prime of `(y)` is one more. See also [EGA, IV 10.5.1]. -/
private theorem infinite_setOf_height_eq_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] {P : Ideal R} [P.IsPrime] (hP : 2 ≤ P.height) :
    {p : Ideal R | p.IsPrime ∧ p.height = 1}.Infinite := by
  intro hfin
  obtain ⟨y, hyP, hy⟩ := exists_mem_forall_notMem_of_forall_not_le (hfin.insert ⊥) (I := P)
    (by rintro q (rfl | ⟨hq, -⟩); exacts [Ideal.isPrime_bot, hq])
    (by
      rintro q hq hle
      have h2 := hP.trans (Ideal.height_mono hle)
      rcases hq with rfl | ⟨-, hq1⟩
      · simp at h2
      · simp [hq1] at h2)
  have hy0 : y ≠ 0 := fun h ↦ hy ⊥ (Set.mem_insert _ _) (h ▸ Ideal.zero_mem ⊥)
  obtain ⟨⟨q, hq⟩⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {y}) fun h ↦
    ‹P.IsPrime›.ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hyP))
  have hqp : q.IsPrime := hq.1.1
  have hyq : y ∈ q := hq.1.2 (Ideal.mem_span_singleton_self y)
  exact hy q (Set.mem_insert_of_mem _
    ⟨hqp, (mem_minimalPrimes_span_singleton_iff_height_eq_one hy0 hyq).mp hq⟩) hyq

/-- A nonempty open subset of the spectrum of a Noetherian local domain of dimension at least
two is infinite. See also [EGA, IV 10.5.1]. -/
@[stacks 02IG]
theorem _root_.PrimeSpectrum.infinite_of_two_le_ringKrullDim (R : Type*) [CommRing R]
    [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] (hR : 2 ≤ ringKrullDim R) (U : Set (PrimeSpectrum R))
    (hU : IsOpen U) (hU' : U.Nonempty) : U.Infinite := by
  obtain ⟨p₀, hp₀U⟩ := hU'
  obtain ⟨V, ⟨x, hx⟩, hp₀V, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp₀U hU
  subst hx
  have hx0 : x ≠ 0 := fun h ↦
    (PrimeSpectrum.mem_basicOpen _ _).mp hp₀V (h ▸ p₀.asIdeal.zero_mem)
  have h2 : 2 ≤ (maximalIdeal R).height := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)] at hR
    exact WithBot.coe_le_coe.mp hR
  refine Set.Infinite.mono hVU (Set.Infinite.of_image PrimeSpectrum.asIdeal
    (Set.Infinite.mono ?_ ((infinite_setOf_height_eq_one h2).sdiff
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {x})))))
  rintro p ⟨⟨hp, hp1⟩, hpm⟩
  exact ⟨⟨p, hp⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr fun hxp ↦
    hpm ((mem_minimalPrimes_span_singleton_iff_height_eq_one hx0 hxp).mpr hp1), rfl⟩

end DCAG.Spectrum.InfiniteOpens
