/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjAwayBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ProjBaseChange

/-!
# `Away 𝒜 f` as the direct limit of the homogeneous pieces `𝒜 (n • d)`

The degree-zero homogeneous localization `HomogeneousLocalization.Away 𝒜 f` of a graded ring at a
homogeneous element `f` of degree `d` is presented as the direct limit of the pieces `𝒜 (n • d)`
along multiplication by `f`. The pieces are taken as modules over the degree-zero part `𝒜 0`, and
every element of `M ⊗[𝒜 0] Away 𝒜 f` comes from `M ⊗[𝒜 0] 𝒜 (n • d)` for a single `n`. The file
also forms the tensor product `(S ⊗[R] 𝒜) 0 ⊗_{𝒜 0} Away 𝒜 a` of the chart-level base change of
`Proj`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjAwayBaseChange.gradedZeroMap`: the ring homomorphism
  `𝒜 0 ⟶ (S ⊗[R] 𝒜) 0`.

## Main results

* `DCAG.AlgebraicGeometry.ProjAwayBaseChange.awayMk_eq_zero_iff`: a fraction with denominator
  `f ^ n` vanishes exactly when a power of `f` annihilates its numerator.
* `DCAG.AlgebraicGeometry.ProjAwayBaseChange.awayMk_eq_iff`: two fractions with denominators
  `f ^ n` and `f ^ m` agree exactly when the cross products agree after multiplication by some
  power of `f`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open HomogeneousLocalization

universe u w

namespace DCAG.AlgebraicGeometry.ProjAwayBaseChange

/-! ### Fractions with a prescribed denominator -/

section Fractions

variable {ι B τ : Type*} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] [AddCommMonoid ι]
  [DecidableEq ι] (ℬ : ι → τ) [GradedRing ℬ] {f : B} {d : ι} (hf : f ∈ ℬ d)

/-- A fraction with denominator a power of `f` vanishes if and only if some power of `f`
annihilates its numerator. -/
public theorem awayMk_eq_zero_iff (n : ℕ) (x : B) (hx : x ∈ ℬ (n • d)) :
    Away.mk ℬ hf n x hx = 0 ↔ ∃ k : ℕ, f ^ k * x = 0 := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk,
    HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  exact ⟨fun ⟨⟨_, k, rfl⟩, hc⟩ ↦ ⟨k, hc⟩, fun ⟨k, hk⟩ ↦ ⟨⟨f ^ k, k, rfl⟩, hk⟩⟩

/-- Two fractions with denominators powers of `f` agree if and only if the cross products agree
after multiplication by a power of `f`. -/
public theorem awayMk_eq_iff (n m : ℕ) (x y : B) (hx : x ∈ ℬ (n • d)) (hy : y ∈ ℬ (m • d)) :
    Away.mk ℬ hf n x hx = Away.mk ℬ hf m y hy ↔
      ∃ k : ℕ, f ^ k * (f ^ m * x) = f ^ k * (f ^ n * y) := by
  rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨fun ⟨⟨_, k, rfl⟩, hc⟩ ↦ ⟨k, hc⟩, fun ⟨k, hk⟩ ↦ ⟨⟨f ^ k, k, rfl⟩, hk⟩⟩

/-- Multiplying the numerator and the denominator of a fraction by `f ^ k` leaves it
unchanged. -/
public theorem awayMk_mulPow (n k : ℕ) (x : B) (hx : x ∈ ℬ (n • d))
    (hx' : f ^ k * x ∈ ℬ ((n + k) • d)) :
    Away.mk ℬ hf (n + k) (f ^ k * x) hx' = Away.mk ℬ hf n x hx := by
  rw [awayMk_eq_iff]
  exact ⟨0, by ring⟩

/-- Fractions with a common denominator add numeratorwise. -/
public theorem awayMk_add (n : ℕ) (x y : B) (hx : x ∈ ℬ (n • d)) (hy : y ∈ ℬ (n • d)) :
    Away.mk ℬ hf n (x + y) (add_mem hx hy) =
      Away.mk ℬ hf n x hx + Away.mk ℬ hf n y hy := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk,
    Localization.add_mk_self]

end Fractions

/-! ### The degree-zero algebra structures of the chart-level base change -/

section BaseChange

open DCAG.ProjBaseChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]
  {d : ℕ} {a : A}

/-- The ring homomorphism `𝒜 0 ⟶ (S ⊗[R] 𝒜) 0` induced on degree-zero parts by
`a ↦ 1 ⊗ₜ a`. -/
public def gradedZeroMap : (𝒜 0) →+* (grading 𝒜 S 0) :=
  (includeRight 𝒜 S).gradedZeroRingHom

end BaseChange

end DCAG.AlgebraicGeometry.ProjAwayBaseChange

end
