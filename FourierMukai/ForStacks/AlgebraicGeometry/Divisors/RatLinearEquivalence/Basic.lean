/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Additive
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs

/-!
# Properties of rational linear equivalence

Rational linear equivalence is an equivalence relation on the divisors with rational coefficients on
a normal scheme.  Pullbacks of `ℚ`-Cartier divisors preserve it.

## Main results

* `AlgebraicGeometry.isRatLinearlyEquivalent_equivalence`: it is an equivalence relation.
* `AlgebraicGeometry.IsRatLinearlyEquivalent.ratCartierPullback`: pullbacks preserve it.
* `AlgebraicGeometry.IsRatCartier.isRatLinearlyEquivalent_zero`: on the spectrum of a local ring,
  every `ℚ`-Cartier divisor is `ℚ`-linearly equivalent to zero.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 10.6.

## Tags

rational linear equivalence, rational Cartier divisor, principal divisor
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- The condition in terms of the coefficients. -/
theorem isRatLinearlyEquivalent_iff {D D' : AlgebraicCycle W ℚ} :
    IsRatLinearlyEquivalent D D' ↔ ∃ (r : ℕ) (f : W.GenericFunctions), 0 < r ∧
      (∀ η, f η ≠ 0) ∧ ∀ x, r * (D x - D' x) = W.orderAt f x := by
  refine exists₂_congr fun r f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp

namespace IsRatLinearlyEquivalent

theorem refl (D : AlgebraicCycle W ℚ) : IsRatLinearlyEquivalent D D :=
  isRatLinearlyEquivalent_iff.2 ⟨1, 1, one_pos, Scheme.isUnit_iff_forall_ne_zero.1 isUnit_one,
    fun x ↦ by rw [Scheme.orderAt_one]; simp⟩

theorem symm {D D' : AlgebraicCycle W ℚ} (h : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent D' D := by
  obtain ⟨r, f, hr, hf, h⟩ := isRatLinearlyEquivalent_iff.1 h
  obtain ⟨u, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hf
  refine isRatLinearlyEquivalent_iff.2 ⟨r, ↑u⁻¹, hr,
    Scheme.isUnit_iff_forall_ne_zero.1 u⁻¹.isUnit, fun x ↦ ?_⟩
  rw [Scheme.orderAt_units_inv, Int.cast_neg, ← h x]
  ring

theorem trans {D D' D'' : AlgebraicCycle W ℚ} (h : IsRatLinearlyEquivalent D D')
    (h' : IsRatLinearlyEquivalent D' D'') : IsRatLinearlyEquivalent D D'' := by
  obtain ⟨r, f, hr, hf, h⟩ := isRatLinearlyEquivalent_iff.1 h
  obtain ⟨s, g, hs, hg, h'⟩ := isRatLinearlyEquivalent_iff.1 h'
  have hf' := Scheme.isUnit_iff_forall_ne_zero.1
    ((Scheme.isUnit_iff_forall_ne_zero.2 hf).pow s)
  have hg' := Scheme.isUnit_iff_forall_ne_zero.1
    ((Scheme.isUnit_iff_forall_ne_zero.2 hg).pow r)
  refine isRatLinearlyEquivalent_iff.2 ⟨r * s, f ^ s * g ^ r, Nat.mul_pos hr hs,
    Scheme.isUnit_iff_forall_ne_zero.1 ((Scheme.isUnit_iff_forall_ne_zero.2 hf').mul
      (Scheme.isUnit_iff_forall_ne_zero.2 hg')), fun x ↦ ?_⟩
  rw [Scheme.orderAt_mul (hf' _) (hg' _), Scheme.orderAt_pow (hf _), Scheme.orderAt_pow (hg _)]
  push_cast
  rw [← h x, ← h' x]
  ring

end IsRatLinearlyEquivalent

/-- `ℚ`-linear equivalence is an equivalence relation. -/
theorem isRatLinearlyEquivalent_equivalence :
    Equivalence (IsRatLinearlyEquivalent (W := W)) :=
  ⟨.refl, .symm, .trans⟩

/-- **Remark 10.6** (`rem:klt-models-divisors`), pullbacks: the pullback of `ℚ`-Cartier divisors
along a morphism of normal schemes which maps generic points to generic points preserves `ℚ`-linear
equivalence.

Source statement: "Pullbacks of $\mathbb{Q}$-Cartier $\mathbb{Q}$-divisors along morphisms of models
preserve $\mathbb{Q}$-linear equivalence." -/
@[paper Lan26m "rem:klt-models-divisors" "(pullbacks)"]
theorem IsRatLinearlyEquivalent.ratCartierPullback [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {D D' : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) (hD' : IsRatCartier D') (hDD' : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent (AlgebraicGeometry.ratCartierPullback h hh hD)
      (AlgebraicGeometry.ratCartierPullback h hh hD') := by
  obtain ⟨r, f, hr, hf, hDf⟩ := hDD'
  have hE := isRatCartier_principalCycle hf
  have e : r • D = r • D' + (principalCycle f).toRat := by
    rw [← hDf, smul_sub, add_sub_cancel]
  have h1 := ratCartierPullback_nsmul h hh hD r (hD.nsmul r)
  have h2 := ratCartierPullback_add h hh (hD'.nsmul r) hE ((hD'.nsmul r).add hE)
  simp only [e] at h1
  refine ⟨r, h.genericPullback hh f, hr, h.genericPullback_ne_zero hh hf, ?_⟩
  rw [smul_sub, sub_eq_iff_eq_add', ← ratCartierPullback_nsmul h hh hD' r (hD'.nsmul r),
    ← ratCartierPullback_principalCycle h hh hf hE, ← h2, h1]

/-- A `ℚ`-Cartier divisor on a scheme with a point to which every point specializes is `ℚ`-linearly
equivalent to zero. -/
theorem IsRatCartier.isRatLinearlyEquivalent_zero_of_forall_specializes {D : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) {x₀ : W} (hx₀ : ∀ x : W, x ⤳ x₀) : IsRatLinearlyEquivalent D 0 := by
  obtain ⟨n, hn, hloc⟩ := hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc x₀
  exact isRatLinearlyEquivalent_iff.2 ⟨n, ψ, hn, hψ.ne_zero, fun x ↦ by
    simpa using hψ.mul_apply_eq x ((hx₀ x).mem_open U.isOpen hU)⟩

/-- **Remark 10.6** (`rem:klt-models-divisors`), divisors on the base: every `ℚ`-Cartier divisor on
the spectrum of a local ring is `ℚ`-linearly equivalent to zero.

Source statement: "Since $X$ is local, every $\mathbb{Q}$-Cartier $\mathbb{Q}$-divisor on $X$ is
$\mathbb{Q}$-linearly equivalent to zero." -/
@[paper Lan26m "rem:klt-models-divisors" "(divisors on the base)"]
theorem IsRatCartier.isRatLinearlyEquivalent_zero {R : CommRingCat.{u}} [IsLocalRing R]
    [IsNormal (Spec R)] [IsLocallyNoetherian (Spec R)] {D : AlgebraicCycle (Spec R) ℚ}
    (hD : IsRatCartier D) : IsRatLinearlyEquivalent D 0 :=
  hD.isRatLinearlyEquivalent_zero_of_forall_specializes (x₀ := IsLocalRing.closedPoint R)
    fun x ↦ IsLocalRing.specializes_closedPoint x

/-- **Remark 10.6** (`rem:klt-models-divisors`), pullbacks from the base: the pullback of a
`ℚ`-Cartier divisor on the spectrum of a local ring is `ℚ`-linearly equivalent to zero.

Source statement: "Hence, so is its pullback to $V$." -/
@[paper Lan26m "rem:klt-models-divisors" "(pullbacks from the base)"]
theorem IsRatCartier.isRatLinearlyEquivalent_ratCartierPullback_zero {R : CommRingCat.{u}}
    [IsLocalRing R] [IsNormal (Spec R)] [IsLocallyNoetherian (Spec R)] [IsNormal Y]
    [IsLocallyNoetherian Y] (h : Y ⟶ Spec R)
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints (Spec R)))
    {D : AlgebraicCycle (Spec R) ℚ} (hD : IsRatCartier D) :
    IsRatLinearlyEquivalent (AlgebraicGeometry.ratCartierPullback h hh hD) 0 := by
  have h0 := hD.nsmul 0
  have h1 := hD.isRatLinearlyEquivalent_zero.ratCartierPullback h hh hD (zero_nsmul D ▸ h0)
  have h2 := ratCartierPullback_nsmul h hh hD 0 h0
  simp only [zero_nsmul] at h2
  rwa [h2] at h1

end AlgebraicGeometry
