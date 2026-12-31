/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/Jacobson.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# The Jacobson radical of a ring of dimension at most one

Let `x` be an element of the Jacobson radical of a domain of dimension at most one. Every nonzero
element of the domain divides a power of `x`.

## Main results

* `Ring.exists_dvd_pow_of_mem_jacobson`: every nonzero element divides a power of `x`.
* `Ring.exists_algebraMap_eq_pow_mul`: every element of the fraction field lies in the domain after
  multiplication by a power of `x`.
* `Ring.isUnit_add_of_isUnit_of_mem_jacobson`: the sum of a unit and an element of the Jacobson
  radical is a unit.
* `Ring.mem_jacobson_of_algebraMap_mem`: the Jacobson radical of an integral extension contracts
  into that of the base.

## References

* [Stacks Project, Section 33.41 (Tag 09MX)](https://stacks.math.columbia.edu/tag/09MX)
-/

@[expose] public section

namespace Ring

variable {A : Type*} [CommRing A]

/-- A domain of Krull dimension one has dimension at most one. -/
lemma dimensionLEOne_of_ringKrullDim_eq_one {R : Type*} [CommRing R] [IsDomain R]
    (h : ringKrullDim R = 1) : Ring.DimensionLEOne R :=
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp only [h, Nat.cast_one, le_refl])
  ⟨fun hp hprime ↦ hprime.isMaximal_of_ne_bot hp⟩

/-- In a ring of dimension at most one, every nonzero element divides a power of each element of the
Jacobson radical. -/
lemma exists_dvd_pow_of_mem_jacobson [Ring.DimensionLEOne A] {x : A}
    (hx : x ∈ Ring.jacobson A) {a : A} (ha : a ≠ 0) :
    ∃ n : ℕ, a ∣ x ^ n := by
  have hrad : x ∈ (Ideal.span ({a} : Set A)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    have hP0 : P ≠ ⊥ := fun h ↦
      ha (Ideal.mem_bot.mp (h ▸ hP.1 (Ideal.mem_span_singleton_self a)))
    have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP.2
    exact Ring.jacobson_le_of_isMaximal P hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

/-- Let `x` be an element of the Jacobson radical of a domain of dimension at most one and `z` an
element of the fraction field. The product `x ^ n * z` lies in the domain for some `n`. -/
lemma exists_algebraMap_eq_pow_mul {K : Type*} [IsDomain A] [Ring.DimensionLEOne A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (x : A) (hx : x ∈ Ring.jacobson A) (z : K) :
    ∃ n : ℕ, ∃ y : A, algebraMap A K y = (algebraMap A K x) ^ n * z := by
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := A) z
  have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨n, c, hc⟩ := exists_dvd_pow_of_mem_jacobson hx hb0
  have hbK : algebraMap A K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hcK : (algebraMap A K x) ^ n = (algebraMap A K b) * (algebraMap A K c) := by
    simpa only [map_pow, map_mul] using congrArg (algebraMap A K) hc
  refine ⟨n, a * c, ?_⟩
  rw [map_mul, hcK, ← hdiv]
  field_simp

/-- The sum of a unit and an element of the Jacobson radical is a unit. -/
lemma isUnit_add_of_isUnit_of_mem_jacobson {a b : A} (ha : IsUnit a)
    (hb : b ∈ Ring.jacobson A) : IsUnit (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  have hb_bot : b ∈ Ideal.jacobson (⊥ : Ideal A) := by rwa [Ideal.jacobson_bot]
  have hfactor : (u : A) + b = (b * ((u⁻¹ : Aˣ) : A) + 1) * (u : A) := by
    rw [add_mul, mul_assoc, u.inv_mul]
    ring
  rw [hfactor]
  exact (Ideal.mem_jacobson_bot.mp hb_bot _).mul u.isUnit

/-- If the image of `x` in an integral extension lies in the Jacobson radical, then `x` lies in the
Jacobson radical. -/
lemma mem_jacobson_of_algebraMap_mem {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) {x : R}
    (hx : algebraMap R S x ∈ Ideal.jacobson (⊥ : Ideal S)) :
    x ∈ Ideal.jacobson (⊥ : Ideal R) := by
  rw [Ideal.jacobson, Ideal.mem_sInf] at hx ⊢
  intro m hm
  have := hm.2
  obtain ⟨n, hn, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) m
    (((RingHom.injective_iff_ker_eq_bot _).mp hinj).trans_le bot_le)
  rw [← he]
  exact hx ⟨bot_le, hn⟩

end Ring
