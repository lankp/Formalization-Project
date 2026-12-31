/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/AwayDirectLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# The degree-zero localization at a homogeneous element as a direct limit

Let `A` be a graded ring and `a ∈ 𝒜 d`. The ring `A_(a)` of the fractions `x / aⁿ` with
`x ∈ 𝒜 (n • d)` is the direct limit of `𝒜 0 → 𝒜 d → 𝒜 (2 • d) → ⋯`, with multiplication by `a` as
transition maps.

## Main definitions

* `HomogeneousLocalization.Away.mkLinearMap`: the map `x ↦ x / aⁿ` on `𝒜 (n • d)`.

## Main results

* `HomogeneousLocalization.Away.mk_eq_mk_iff`, `HomogeneousLocalization.Away.mk_eq_zero_iff`:
  equality of fractions.
* `HomogeneousLocalization.Away.mk_eq_mk_of_le`: a fraction over a larger power of `a`.

## Implementation notes

The direct limit is stated for a grading by `R`-submodules, since Mathlib has no module structure
over `𝒜 0` on the parts of a grading by additive subgroups.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01M8](https://stacks.math.columbia.edu/tag/01M8)
-/

@[expose] public noncomputable section

namespace HomogeneousLocalization.Away

universe u v w

/-! ### Fractions over a common denominator -/

section Elementary

variable {ι : Type u} {A : Type v} {σ : Type w} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]
  {d : ι} {a : A}

/-- Multiplying a homogeneous element of degree `n • d` by `a ^ k` lands in degree
`(n + k) • d`. -/
theorem pow_mul_mem (ha : a ∈ 𝒜 d) {n : ℕ} {x : A} (hx : x ∈ 𝒜 (n • d)) (k : ℕ) :
    a ^ k * x ∈ 𝒜 ((n + k) • d) := by
  rw [add_smul, add_comm (n • d)]
  exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k ha) hx

/-- `x / aⁿ = y / aᵐ` in `Away 𝒜 a` exactly when `a ^ (k + m) * x = a ^ (k + n) * y` for some
`k`. -/
theorem mk_eq_mk_iff (ha : a ∈ 𝒜 d) (n m : ℕ) (x y : A)
    (hx : x ∈ 𝒜 (n • d)) (hy : y ∈ 𝒜 (m • d)) :
    Away.mk 𝒜 ha n x hx = Away.mk 𝒜 ha m y hy ↔
      ∃ k : ℕ, a ^ (k + m) * x = a ^ (k + n) * y := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  constructor
  · rintro ⟨⟨c, k, (rfl : a ^ k = c)⟩, hc⟩
    exact ⟨k, by simpa only [pow_add, mul_assoc] using hc⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨a ^ k, k, rfl⟩, by simpa only [pow_add, mul_assoc] using hk⟩

/-- A fraction is zero if and only if some power of `a` annihilates its numerator. -/
theorem mk_eq_zero_iff (ha : a ∈ 𝒜 d) (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) :
    Away.mk 𝒜 ha n x hx = 0 ↔ ∃ k : ℕ, a ^ k * x = 0 := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := s.property
    exact ⟨k, by simpa only [hk] using hs⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨a ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers a) k⟩, hk⟩

/-- A fraction does not change when numerator and denominator are multiplied by a power of `a`. -/
theorem mk_eq_mk_of_le (ha : a ∈ 𝒜 d) {n m : ℕ} (hnm : n ≤ m) (x : A)
    (hx : x ∈ 𝒜 (n • d)) (h : a ^ (m - n) * x ∈ 𝒜 (m • d)) :
    Away.mk 𝒜 ha m (a ^ (m - n) * x) h = Away.mk 𝒜 ha n x hx :=
  (mk_eq_mk_iff 𝒜 ha m n _ x h hx).mpr
    ⟨0, by rw [zero_add, zero_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm]⟩

end Elementary

end HomogeneousLocalization.Away
