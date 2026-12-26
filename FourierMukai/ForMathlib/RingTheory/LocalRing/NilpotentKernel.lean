/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Surjections with nil kernel onto local rings

If `f : R → S` is a surjective homomorphism of commutative rings whose kernel consists of nilpotent
elements, then `f` is local, and `R` is local if `S` is.

## Main results

* `RingHom.isLocalHom_of_ker_nil`: such a homomorphism is local.
* `IsLocalRing.of_surjective_of_ker_nil`: the ring `R` is local if `S` is.
-/

public section

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}

/-- A surjective homomorphism whose kernel consists of nilpotent elements is local. -/
theorem RingHom.isLocalHom_of_ker_nil (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → IsNilpotent x) : IsLocalHom f where
  map_nonunit a ha := by
    obtain ⟨c, hc⟩ := ha.exists_right_inv
    obtain ⟨b, rfl⟩ := hf c
    have h : IsNilpotent (a * b - 1) := hker _ (by rw [map_sub, map_mul, hc, map_one, sub_self])
    have h' : IsUnit (a * b) := by simpa only [sub_add_cancel] using h.isUnit_add_one
    exact isUnit_of_mul_isUnit_left h'

/-- If `S` is local and `R → S` is surjective with kernel consisting of nilpotent elements, then `R`
is local. -/
theorem IsLocalRing.of_surjective_of_ker_nil [IsLocalRing S] (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → IsNilpotent x) : IsLocalRing R :=
  haveI := RingHom.isLocalHom_of_ker_nil hf hker
  f.domain_isLocalRing
