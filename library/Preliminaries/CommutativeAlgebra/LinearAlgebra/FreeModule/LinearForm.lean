/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Bases adapted to a linear form

## Main results

* `Module.exists_basis_forall_succ_eq_zero`: a nonzero linear form on a lattice is zero on all but
  the first element of a suitable basis.

## Tags

lattice, basis, linear form
-/

public section

open Module

/-- For a nonzero linear form `φ` on a lattice `M` there is a basis of `M` whose first element has a
positive value and whose other elements lie in the kernel of `φ`. -/
theorem Module.exists_basis_forall_succ_eq_zero {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {φ : M →ₗ[ℤ] ℤ} (hφ : φ ≠ 0) :
    ∃ (n : ℕ) (b : Basis (Fin (n + 1)) ℤ M), 0 < φ (b 0) ∧ ∀ i : Fin n, φ (b i.succ) = 0 := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (LinearMap.range φ)).principal
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hφ (LinearMap.range_eq_bot.1 (by simpa using ha))
  obtain ⟨u, hu⟩ : |a| ∈ LinearMap.range φ := by
    rw [ha]; exact Submodule.mem_span_singleton.2 (by
      rcases abs_choice a with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩)
  have hpos : 0 < φ u := hu ▸ abs_pos.2 ha0
  refine ⟨_, Basis.mkFinCons u (Module.finBasis ℤ (LinearMap.ker φ)) (fun c x hx h ↦ ?_) fun z ↦ ?_,
    ?_, fun i ↦ ?_⟩
  · have := congr(φ $h)
    simp only [map_add, map_smul, LinearMap.mem_ker.1 hx, add_zero, smul_eq_mul, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  · obtain ⟨c, hc⟩ : a ∣ φ z := by
      have : φ z ∈ LinearMap.range φ := ⟨z, rfl⟩
      rw [ha] at this
      exact Ideal.mem_span_singleton.1 this
    obtain ⟨s, hs⟩ : φ u ∣ φ z := hu ▸ (abs_dvd a _).2 ⟨c, hc⟩
    exact ⟨-s, by rw [LinearMap.mem_ker, map_add, map_smul, hs, smul_eq_mul]; ring⟩
  · simpa using hpos
  · simp
