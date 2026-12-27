/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic

/-!
# Sums and multiples of rational Cartier divisors

Sums and natural multiples of `ℚ`-Cartier divisors are `ℚ`-Cartier, and the pullback of `ℚ`-Cartier
divisors is additive.  The pullback of the divisor of a rational function is the divisor of the
pulled back function.

## Main results

* `AlgebraicGeometry.IsRatCartier.add`, `AlgebraicGeometry.IsRatCartier.nsmul`: sums and multiples.
* `AlgebraicGeometry.ratCartierPullback_add`, `AlgebraicGeometry.ratCartierPullback_nsmul`: their
  pullbacks.
* `AlgebraicGeometry.ratCartierPullback_principalCycle`: the pullback of the divisor of a function.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (2) and
  Remark 10.6.

## Tags

rational Cartier divisor, pullback
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W]

private theorem pow_ne_zero_of_forall {f : W.GenericFunctions} (hf : ∀ η, f η ≠ 0) (k : ℕ) :
    ∀ η, (f ^ k) η ≠ 0 :=
  Scheme.isUnit_iff_forall_ne_zero.1 ((Scheme.isUnit_iff_forall_ne_zero.2 hf).pow k)

private theorem mul_ne_zero_of_forall {f g : W.GenericFunctions} (hf : ∀ η, f η ≠ 0)
    (hg : ∀ η, g η ≠ 0) : ∀ η, (f * g) η ≠ 0 :=
  Scheme.isUnit_iff_forall_ne_zero.1
    ((Scheme.isUnit_iff_forall_ne_zero.2 hf).mul (Scheme.isUnit_iff_forall_ne_zero.2 hg))

variable [IsLocallyNoetherian W] {D D' : AlgebraicCycle W ℚ}

/-- If $nD = \operatorname{div}(\psi)$ on `U` and $mD' = \operatorname{div}(\varphi)$ on `V`, then
$nm(D + D') = \operatorname{div}(\psi^m \varphi^n)$ on $U \cap V$. -/
theorem IsLocalEquation.add {n m : ℕ} {U V : W.Opens} {ψ φ : W.GenericFunctions}
    (hψ : IsLocalEquation D n U ψ) (hφ : IsLocalEquation D' m V φ) :
    IsLocalEquation (D + D') (n * m) (U ⊓ V) (ψ ^ m * φ ^ n) where
  ne_zero := mul_ne_zero_of_forall (pow_ne_zero_of_forall hψ.ne_zero m)
    (pow_ne_zero_of_forall hφ.ne_zero n)
  mul_apply_eq x hx := by
    rw [Scheme.orderAt_mul (pow_ne_zero_of_forall hψ.ne_zero m _)
      (pow_ne_zero_of_forall hφ.ne_zero n _), Scheme.orderAt_pow (hψ.ne_zero _),
      Scheme.orderAt_pow (hφ.ne_zero _)]
    push_cast
    rw [← hψ.mul_apply_eq x hx.1, ← hφ.mul_apply_eq x hx.2]
    change (n * m : ℚ) * (D x + D' x) = _
    ring

/-- If $nD = \operatorname{div}(\psi)$ on `U`, then $n(kD) = \operatorname{div}(\psi^k)$ on `U`. -/
theorem IsLocalEquation.nsmul {n : ℕ} {U : W.Opens} {ψ : W.GenericFunctions}
    (hψ : IsLocalEquation D n U ψ) (k : ℕ) : IsLocalEquation (k • D) n U (ψ ^ k) where
  ne_zero := pow_ne_zero_of_forall hψ.ne_zero k
  mul_apply_eq x hx := by
    rw [Scheme.orderAt_pow (hψ.ne_zero _)]
    push_cast
    rw [← hψ.mul_apply_eq x hx]
    simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    ring

theorem IsRatCartier.add (hD : IsRatCartier D) (hD' : IsRatCartier D') : IsRatCartier (D + D') := by
  obtain ⟨n, hn, hloc⟩ := hD
  obtain ⟨m, hm, hloc'⟩ := hD'
  refine ⟨n * m, Nat.mul_pos hn hm, fun x ↦ ?_⟩
  obtain ⟨U, ψ, hU, hψ⟩ := hloc x
  obtain ⟨V, φ, hV, hφ⟩ := hloc' x
  exact ⟨U ⊓ V, _, ⟨hU, hV⟩, hψ.add hφ⟩

theorem IsRatCartier.nsmul (hD : IsRatCartier D) (k : ℕ) : IsRatCartier (k • D) := by
  obtain ⟨n, hn, hloc⟩ := hD
  refine ⟨n, hn, fun x ↦ ?_⟩
  obtain ⟨U, ψ, hU, hψ⟩ := hloc x
  exact ⟨U, _, hU, hψ.nsmul k⟩

variable [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
  (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))

/-- $h^*(D + D') = h^*D + h^*D'$. -/
theorem ratCartierPullback_add (hD : IsRatCartier D) (hD' : IsRatCartier D')
    (hs : IsRatCartier (D + D')) : ratCartierPullback h hh hs =
      ratCartierPullback h hh hD + ratCartierPullback h hh hD' := by
  ext y
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨m, hm, hloc'⟩ := id hD'
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  obtain ⟨V, φ, hV, hφ⟩ := hloc' (h y)
  have h1 := (isLocalEquation_ratCartierPullback h hh hs (hψ.add hφ)).mul_apply_eq y ⟨hU, hV⟩
  have h2 := ((isLocalEquation_ratCartierPullback h hh hD hψ).add
    (isLocalEquation_ratCartierPullback h hh hD' hφ)).mul_apply_eq y ⟨hU, hV⟩
  rw [map_mul, map_pow, map_pow, ← h2] at h1
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.mul_pos hn hm).ne') h1

/-- $h^*(kD) = k h^*D$. -/
theorem ratCartierPullback_nsmul (hD : IsRatCartier D) (k : ℕ) (hs : IsRatCartier (k • D)) :
    ratCartierPullback h hh hs = k • ratCartierPullback h hh hD := by
  ext y
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  have h1 := (isLocalEquation_ratCartierPullback h hh hs (hψ.nsmul k)).mul_apply_eq y hU
  have h2 := ((isLocalEquation_ratCartierPullback h hh hD hψ).nsmul k).mul_apply_eq y hU
  rw [map_pow, ← h2] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h1

/-- $h^*\operatorname{div}(f) = \operatorname{div}(h^*f)$. -/
theorem ratCartierPullback_principalCycle {f : W.GenericFunctions} (hf : ∀ η, f η ≠ 0)
    (hs : IsRatCartier (principalCycle f).toRat) :
    ratCartierPullback h hh hs = (principalCycle (h.genericPullback hh f)).toRat := by
  ext y
  have h1 := (isLocalEquation_ratCartierPullback h hh hs (n := 1) (U := ⊤) (ψ := f)
    ⟨hf, fun x _ ↦ by simp⟩).mul_apply_eq y trivial
  simpa using h1

end AlgebraicGeometry
