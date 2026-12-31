/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperGeomConnected/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Integral algebras over a field

Let `A` be an integral algebra over a field.

## Main results

In the namespace `DCAG.RingTheory.IntegralOverField`:

* `krullDimLE_zero`: `A` has dimension at most `0`.
* `isUnit_or_isNilpotent`: if `0` and `1` are the only idempotents, then every element is a unit or
  nilpotent.
* `isLocalRing_and_krullDimLE_zero`: then `A`, if not zero, is a local ring.

## References

* [Stacks Project, Tag 0FD1](https://stacks.math.columbia.edu/tag/0FD1)
* [Stacks Project, Tag 00KH](https://stacks.math.columbia.edu/tag/00KH)
-/

@[expose] public section

open Polynomial

universe u v

namespace DCAG.RingTheory.IntegralOverField

section

variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A]

/-- An algebra integral over a field has Krull dimension at most `0`: every prime is maximal. -/
theorem krullDimLE_zero [Algebra.IsIntegral K A] : Ring.KrullDimLE 0 A := by
  rw [Ring.krullDimLE_zero_iff]
  intro I hI
  refine Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := K) I ?_
  have hp : (I.comap (algebraMap K A)).IsPrime := Ideal.comap_isPrime _ _
  obtain h | h := (I.comap (algebraMap K A)).eq_bot_or_top
  · rw [Ideal.under, h]; exact Ideal.bot_isMaximal
  · exact absurd h hp.ne_top

/-- If `x` satisfies a polynomial over `K` whose constant coefficient is nonzero, then `x` is a
unit. -/
theorem isUnit_of_coeff_zero_ne_zero {x : A} {p : K[X]} (hpx : aeval x p = 0)
    (h0 : p.coeff 0 ≠ 0) : IsUnit x := by
  have key : x * aeval x p.divX = -algebraMap K A (p.coeff 0) := by
    have h : aeval x (X * p.divX + C (p.coeff 0)) = 0 := by rw [X_mul_divX_add]; exact hpx
    simp only [map_add, map_mul, aeval_X, aeval_C] at h
    linear_combination h
  refine isUnit_of_mul_isUnit_left (y := aeval x p.divX) ?_
  rw [key]
  exact ((isUnit_iff_ne_zero.mpr h0).map (algebraMap K A)).neg

/-- If the only idempotents of `A` are `0` and `1`, then every element of `A` integral over the
field `K` is either a unit or nilpotent. -/
theorem isUnit_or_isNilpotent (hidem : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) {x : A}
    (hx : IsIntegral K x) : IsUnit x ∨ IsNilpotent x := by
  obtain ⟨p, hpm, hpx⟩ := hx
  by_cases h0 : p.coeff 0 = 0
  swap
  · exact Or.inl (isUnit_of_coeff_zero_ne_zero hpx h0)
  have hm : 0 < p.rootMultiplicity 0 := (rootMultiplicity_pos hpm.ne_zero).mpr (by
    simpa [IsRoot, ← coeff_zero_eq_eval_zero] using h0)
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hpm.ne_zero 0
  generalize p.rootMultiplicity 0 = m at hm hpq
  rw [C_0, sub_zero] at hpq hq
  obtain ⟨u, v, huv⟩ := (prime_X.coprime_iff_not_dvd.mpr hq).pow_left (m := m)
  have hxq : x ^ m * aeval x q = 0 := by
    simpa [hpq] using (aeval_def x p).trans hpx
  have h1 : aeval x u * x ^ m + aeval x v * aeval x q = 1 := by
    simpa using congrArg (aeval x) huv
  obtain he | he := hidem (aeval x u * x ^ m) (by
    rw [IsIdempotentElem]
    linear_combination (aeval x u * x ^ m) * h1 - (aeval x u * aeval x v) * hxq)
  · exact Or.inr ⟨m, by linear_combination (-x ^ m) * h1 + x ^ m * he + aeval x v * hxq⟩
  · exact Or.inl ((isUnit_pow_iff hm.ne').mp (.of_mul_eq_one_right _ he))

/-- A nontrivial algebra integral over a field whose only idempotents are `0` and `1` is a local
ring of Krull dimension `0`;  equivalently, its spectrum is a single point. -/
theorem isLocalRing_and_krullDimLE_zero [Nontrivial A] [Algebra.IsIntegral K A]
    (hidem : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Ring.KrullDimLE 0 A ∧ IsLocalRing A := by
  refine ((Ring.krullDimLE_zero_and_isLocalRing_tfae A).out 3 1 rfl rfl).mp fun x ↦ ?_
  refine ⟨fun hnil hunit ↦ ?_, fun hunit ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hnil
    have h1 : IsUnit (x ^ n) := hunit.pow n
    rw [hn, isUnit_zero_iff] at h1
    exact zero_ne_one h1
  · exact (isUnit_or_isNilpotent hidem
      (Algebra.IsIntegral.isIntegral (R := K) x)).resolve_left hunit

/-- The spectrum of a nontrivial algebra integral over a field whose only idempotents are `0`
and `1` is a subsingleton. -/
theorem subsingleton_primeSpectrum [Nontrivial A] [Algebra.IsIntegral K A]
    (hidem : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : Subsingleton (PrimeSpectrum A) :=
  have h := isLocalRing_and_krullDimLE_zero (K := K) hidem
  have := h.1
  have := h.2
  Ring.KrullDimLE.subsingleton_primeSpectrum A

end

/-- If `φ : F →+* B` is an integral ring homomorphism out of a field, then `B` has Krull dimension
at most `0`. -/
theorem krullDimLE_zero_of_isIntegral {F B : Type*} [Field F] [CommRing B] (φ : F →+* B)
    (hφ : φ.IsIntegral) : Ring.KrullDimLE 0 B := by
  let := φ.toAlgebra
  have : Algebra.IsIntegral F B := algebraMap_isIntegral_iff.mp hφ
  exact krullDimLE_zero (K := F)

/-- If `φ : F →+* B` is an integral ring homomorphism out of a field and `B` is nontrivial with
no idempotents other than `0` and `1`, then the spectrum of `B` is a subsingleton. -/
theorem subsingleton_primeSpectrum_of_isIntegral {F B : Type*} [Field F] [CommRing B]
    [Nontrivial B] (φ : F →+* B) (hφ : φ.IsIntegral)
    (hidem : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : Subsingleton (PrimeSpectrum B) := by
  let := φ.toAlgebra
  have : Algebra.IsIntegral F B := algebraMap_isIntegral_iff.mp hφ
  exact subsingleton_primeSpectrum (K := F) hidem

end DCAG.RingTheory.IntegralOverField
