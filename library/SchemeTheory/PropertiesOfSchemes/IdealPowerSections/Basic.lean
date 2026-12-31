/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Linear maps on powers of an ideal

Let `I` be an ideal of a commutative ring `A`, `M` a module and `φ : I ^ n →ₗ[A] M` a linear map.

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerSections.exists_comp_inclusion_eq_zero`: if `I` is finitely
  generated and for every `f ∈ I` a power of `f` annihilates `φ (f ^ n)`, then `φ` is zero on a
  higher power of `I`.

## References

* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM)
-/

@[expose] public section

universe u v w

namespace DCAG.AlgebraicGeometry.IdealPowerSections

/-- For a linear map `φ` on an ideal, `b • φ a = a • φ b`. -/
lemma smul_apply_comm {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    {S : Ideal R} (φ : (S : Ideal R) →ₗ[R] N) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    b • φ ⟨a, ha⟩ = a • φ ⟨b, hb⟩ := by
  rw [← map_smul, ← map_smul]
  congr 1
  exact Subtype.ext (mul_comm b a)

variable (A : Type u) [CommRing A]

variable (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]

/-- If a power of `f ∈ I` annihilates `φ (f ^ n)`, then a power of `f` annihilates the image of `φ`.
-/
lemma pow_mem_annihilator_range (n : ℕ) (φ : (I ^ n : Ideal A) →ₗ[A] M) {f : A}
    (hf : f ∈ I) {k : ℕ} (hk : f ^ k • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ = 0) :
    f ^ (k + n) ∈ (LinearMap.range φ).annihilator := by
  refine Submodule.mem_annihilator.mpr ?_
  rintro m ⟨a, rfl⟩
  have h : (f ^ n) • φ a = (a : A) • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ :=
    smul_apply_comm (S := I ^ n) φ a.2 (Ideal.pow_mem_pow hf n)
  calc f ^ (k + n) • φ a = f ^ k • ((f ^ n) • φ a) := by rw [pow_add, mul_smul]
    _ = (a : A) • (f ^ k • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩) := by rw [h, smul_comm]
    _ = 0 := by rw [hk, smul_zero]

/-- Let `I` be finitely generated. If for every `f ∈ I` a power of `f` annihilates `φ (f ^ n)`, then
`φ` is zero on a higher power of `I`. -/
lemma exists_comp_inclusion_eq_zero (hI : I.FG) (n : ℕ)
    (φ : (I ^ n : Ideal A) →ₗ[A] M)
    (h : ∀ (f : A) (hf : f ∈ I), ∃ k : ℕ, f ^ k • φ ⟨f ^ n, Ideal.pow_mem_pow hf n⟩ = 0) :
    ∃ N : ℕ, φ ∘ₗ Submodule.inclusion
      (Ideal.pow_le_pow_right (I := I) (Nat.le_add_right n N)) = 0 := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (J := (LinearMap.range φ).annihilator)
    (fun f hf ↦ by
      obtain ⟨k, hk⟩ := h f hf
      exact ⟨k + n, pow_mem_annihilator_range A I M n φ hf hk⟩) hI
  refine ⟨N, LinearMap.ext fun a ↦ ?_⟩
  have hK : (I ^ n) * (I ^ N) ≤
      Submodule.map (Submodule.subtype (I ^ n : Ideal A)) (LinearMap.ker φ) :=
    Ideal.mul_le.mpr fun p hp m hm ↦ by
      have hpm : (⟨p * m, Ideal.mul_mem_right _ _ hp⟩ : ↥(I ^ n : Ideal A)) =
          m • (⟨p, hp⟩ : ↥(I ^ n : Ideal A)) := Subtype.ext (mul_comm p m)
      have hzero : φ (⟨p * m, Ideal.mul_mem_right _ _ hp⟩ : ↥(I ^ n : Ideal A)) = 0 := by
        rw [hpm, map_smul]
        exact Submodule.mem_annihilator.mp (hN hm) _ ⟨⟨p, hp⟩, rfl⟩
      exact ⟨⟨p * m, Ideal.mul_mem_right _ _ hp⟩, hzero, rfl⟩
  have ha : (a : A) ∈ (I ^ n) * (I ^ N) := by
    rw [← pow_add]; exact a.2
  obtain ⟨b, hb, hba⟩ := hK ha
  have : Submodule.inclusion (Ideal.pow_le_pow_right (I := I) (Nat.le_add_right n N)) a = b :=
    Subtype.ext hba.symm
  simpa [this] using hb

end DCAG.AlgebraicGeometry.IdealPowerSections
