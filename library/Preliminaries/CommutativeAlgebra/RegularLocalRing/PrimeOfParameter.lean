/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Prime elements of a local ring and prime ideals of height one

Let `R` be a Noetherian ring and `p` be a prime ideal such that the local ring at `p` is a domain.
An element `x` of `R` which is prime in this local ring lies in exactly one prime ideal `q ≤ p` of
height one, and `x` generates `q` in the local ring.

## Main results

* `Ideal.exists_isPrime_map_eq_span_singleton`: existence and uniqueness of `q`.
-/

public section

namespace Ideal

variable {R A : Type*} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]

/-- An element `x` which is a prime element of the local ring `A` at `p`, a domain, lies in exactly
one prime ideal of height one which is contained in `p`, and it generates this ideal in `A`. -/
theorem exists_isPrime_map_eq_span_singleton (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    [IsDomain A] {x : R} (hx : Prime (algebraMap R A x)) :
    ∃ q : Ideal R, q.IsPrime ∧ x ∈ q ∧ q ≤ p ∧ q.height = 1 ∧
      q.map (algebraMap R A) = span {algebraMap R A x} ∧
        ∀ q' : Ideal R, q'.IsPrime → x ∈ q' → q' ≤ p → q'.height = 1 → q' = q := by
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have hP : (span {algebraMap R A x}).IsPrime := (span_singleton_prime hx.ne_zero).2 hx
  let q := (span {algebraMap R A x}).comap (algebraMap R A)
  have hq : q.map (algebraMap R A) = span {algebraMap R A x} :=
    IsLocalization.map_under p.primeCompl A _
  have hh : q.height = 1 := by
    refine (IsLocalization.height_under p.primeCompl (span {algebraMap R A x})).trans ?_
    exact height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hx.ne_zero) hx.not_isUnit
  have : q.IsPrime := hP.comap _
  have hqp : q ≤ p := by
    have := IsLocalization.AtPrime.isLocalRing A p
    refine (comap_mono (IsLocalRing.le_maximalIdeal hP.ne_top)).trans
      (IsLocalization.AtPrime.under_maximalIdeal A p).le
  refine ⟨q, this, mem_comap.2 (mem_span_singleton_self _), hqp, hh, hq,
    fun q' hq' hx' hle h' ↦ ?_⟩
  have hd : Disjoint (p.primeCompl : Set R) q' := Set.disjoint_left.2 fun a ha ha' ↦ ha (hle ha')
  have hqq : q ≤ q' := by
    rw [← IsLocalization.under_map_of_isPrime_disjoint p.primeCompl A hq' hd]
    exact comap_mono ((span_singleton_le_iff_mem _).2 (mem_map_of_mem _ hx'))
  by_contra hne
  have := height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hqq (Ne.symm hne))
  exact absurd (this.trans_eq (h'.trans hh.symm)) (lt_irrefl _)

end Ideal
