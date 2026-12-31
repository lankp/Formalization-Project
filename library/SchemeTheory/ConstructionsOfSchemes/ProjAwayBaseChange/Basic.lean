/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjAwayBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.Divisors.ProjBaseChange

/-!
# Fractions in the degree-zero localization of a graded ring

## Main definitions

* `DCAG.AlgebraicGeometry.ProjAwayBaseChange.gradedZeroMap`: the ring map `𝒜 0 → (S ⊗[R] 𝒜) 0`.

## Main results

* `DCAG.AlgebraicGeometry.ProjAwayBaseChange.awayMk_eq_zero_iff`: when a fraction `x / fⁿ` is zero.
* `DCAG.AlgebraicGeometry.ProjAwayBaseChange.awayMk_eq_iff`: when two fractions are equal.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open HomogeneousLocalization

universe u w

namespace DCAG.AlgebraicGeometry.ProjAwayBaseChange

section Fractions

variable {ι B τ : Type*} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] [AddCommMonoid ι]
  [DecidableEq ι] (ℬ : ι → τ) [GradedRing ℬ] {f : B} {d : ι} (hf : f ∈ ℬ d)

/-- A fraction `x / fⁿ` is zero if and only if a power of `f` annihilates `x`. -/
theorem awayMk_eq_zero_iff (n : ℕ) (x : B) (hx : x ∈ ℬ (n • d)) :
    Away.mk ℬ hf n x hx = 0 ↔ ∃ k : ℕ, f ^ k * x = 0 := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk,
    HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  exact ⟨fun ⟨⟨_, k, rfl⟩, hc⟩ ↦ ⟨k, hc⟩, fun ⟨k, hk⟩ ↦ ⟨⟨f ^ k, k, rfl⟩, hk⟩⟩

/-- Two fractions `x / fⁿ` and `y / fᵐ` are equal if and only if `fᵏ fᵐ x = fᵏ fⁿ y` for some `k`.
-/
theorem awayMk_eq_iff (n m : ℕ) (x y : B) (hx : x ∈ ℬ (n • d)) (hy : y ∈ ℬ (m • d)) :
    Away.mk ℬ hf n x hx = Away.mk ℬ hf m y hy ↔
      ∃ k : ℕ, f ^ k * (f ^ m * x) = f ^ k * (f ^ n * y) := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨fun ⟨⟨_, k, rfl⟩, hc⟩ ↦ ⟨k, hc⟩, fun ⟨k, hk⟩ ↦ ⟨⟨f ^ k, k, rfl⟩, hk⟩⟩

/-- The fractions `fᵏ x / fⁿ⁺ᵏ` and `x / fⁿ` are equal. -/
theorem awayMk_mulPow (n k : ℕ) (x : B) (hx : x ∈ ℬ (n • d))
    (hx' : f ^ k * x ∈ ℬ ((n + k) • d)) :
    Away.mk ℬ hf (n + k) (f ^ k * x) hx' = Away.mk ℬ hf n x hx := by
  rw [awayMk_eq_iff]
  exact ⟨0, by ring⟩

end Fractions

section BaseChange

open DCAG.ProjBaseChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-- The ring map `𝒜 0 → (S ⊗[R] 𝒜) 0`, `a ↦ 1 ⊗ a`. -/
def gradedZeroMap : (𝒜 0) →+* (grading 𝒜 S 0) :=
  (includeRight 𝒜 S).gradedZeroRingHom

end BaseChange

end DCAG.AlgebraicGeometry.ProjAwayBaseChange
