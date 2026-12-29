/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localization of a monoid algebra at a monomial

Let `f : S → T` be an injective homomorphism of commutative monoids and `u` an element of `S` such
that `f u` is invertible in `T`.  If every element of `T` lies in the image of `S` after a multiple
of `f u` is added, then `R[T]` is the localization of `R[S]` at the monomial of `u`.

## Main results

* `AddMonoidAlgebra.isLocalization_away_mapDomainRingHom`: this localization.

## Tags

monoid algebra, localization
-/

@[expose] public section

namespace AddMonoidAlgebra

variable (R : Type*) [CommRing R] {S T : Type*} [AddCommMonoid S] [AddCommMonoid T]

/-- Let `f : S → T` be an injective homomorphism of commutative monoids, `u : S` an element whose
image has an additive inverse `v`, and suppose that for every `t : T` some `t + n • f u` lies in the
image of `f`.  Then `R[T]` is the localization of `R[S]` at the monomial of `u`. -/
theorem isLocalization_away_mapDomainRingHom {f : S →+ T} (hf : Function.Injective f) {u : S}
    {v : T} (huv : f u + v = 0) (h : ∀ t, ∃ (n : ℕ) (s : S), t + n • f u = f s) :
    letI := (mapDomainRingHom R f).toAlgebra
    IsLocalization.Away (single u (1 : R)) (AddMonoidAlgebra R T) := by
  let := (mapDomainRingHom R f).toAlgebra
  have hmap (x : AddMonoidAlgebra R S) :
      algebraMap (AddMonoidAlgebra R S) (AddMonoidAlgebra R T) x = mapDomain f x := rfl
  have hpow (n : ℕ) : mapDomain f (single u (1 : R) ^ n) = single (n • f u) 1 := by
    simp [single_pow, mapDomain_single]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine IsUnit.of_mul_eq_one (single (n • v) 1) ?_
    rw [hmap, hpow, single_mul_single, ← nsmul_add, huv, nsmul_zero, one_mul, one_def]
  · intro x
    suffices ∃ (n : ℕ) (y : AddMonoidAlgebra R S),
        x * mapDomain f (single u (1 : R) ^ n) = mapDomain f y by
      obtain ⟨n, y, hy⟩ := this
      exact ⟨⟨y, _, n, rfl⟩, hy⟩
    induction x using induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨m, b, hb⟩ := hy
      refine ⟨n + m, a * single u 1 ^ m + b * single u 1 ^ n, ?_⟩
      simp only [← mapDomainRingHom_apply, map_add, map_mul, pow_add] at ha hb ⊢
      rw [← ha, ← hb]
      ring
    | single t r =>
      obtain ⟨n, s, hs⟩ := h t
      exact ⟨n, single s r, by rw [hpow, single_mul_single, hs, mul_one, mapDomain_single]⟩
  · intro x y hxy
    exact ⟨1, by rw [mapDomain_injective hf hxy]⟩

end AddMonoidAlgebra
