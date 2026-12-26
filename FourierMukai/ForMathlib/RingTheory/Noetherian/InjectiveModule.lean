/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Injective modules over Noetherian rings

## Main results

* `Module.Injective.exists_pow_smul_smul_sub_eq_zero`: an injective module over a Noetherian ring is
  divisible by every element `s` of the ring, up to `s`-power torsion.

## Tags

injective module, Noetherian ring, divisible module
-/

public section

universe u

namespace Module.Injective

/-- Let `N` be an injective module over a Noetherian ring and `s` an element of the ring.  Every
element of `N` is a multiple of `s` up to an element annihilated by a power of `s`. -/
theorem exists_pow_smul_smul_sub_eq_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    (N : Type u) [AddCommGroup N] [Module R N] (hN : Module.Injective R N) (s : R) (x : N) :
    ∃ (k : ℕ) (y : N), s ^ k • (s • y - x) = 0 := by
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)
    ⟨fun k ↦ Ideal.torsionOf R N (s ^ k • x), monotone_nat_of_le_succ fun k r hr ↦ by
      rw [Ideal.mem_torsionOf_iff] at hr ⊢
      rw [pow_succ', mul_smul, smul_comm, hr, smul_zero]⟩
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R (s ^ (k + 1))
  let g : R →ₗ[R] N := LinearMap.toSpanSingleton R N (s ^ k • x)
  have hfg : LinearMap.ker f ≤ LinearMap.ker g := fun r hr ↦ by
    have h : r ∈ Ideal.torsionOf R N (s ^ (k + 1) • x) := by
      rw [Ideal.mem_torsionOf_iff, ← mul_smul, show r * s ^ (k + 1) = 0 from hr, zero_smul]
    exact (hk (k + 1) (Nat.le_succ k)).ge h
  obtain ⟨h, hh⟩ := hN.out ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker f).liftQ g hfg)
  have h1 : s ^ (k + 1) • h 1 = s ^ k • x := by
    have h2 : h (f 1) = g 1 := hh (Submodule.Quotient.mk 1)
    rwa [LinearMap.toSpanSingleton_apply, map_smul, LinearMap.toSpanSingleton_apply, one_smul,
      ← mul_one (s ^ (k + 1)), ← smul_eq_mul, map_smul, one_smul] at h2
  exact ⟨k, h 1, by rw [smul_sub, ← mul_smul, ← pow_succ, h1, sub_self]⟩

end Module.Injective
