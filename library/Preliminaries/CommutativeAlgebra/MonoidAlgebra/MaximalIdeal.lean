/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The ideal of the vertex of a monoid algebra

## Main results

* `AddMonoidAlgebra.isMaximal_of_forall_single_mem`: a prime ideal of $k[S]$ that contains the $χ^u$
  with `u ≠ 0` is maximal.

## Tags

monoid algebra, maximal ideal
-/

public section

namespace AddMonoidAlgebra

variable {k : Type*} [Field k] {S : Type*} [AddCommMonoid S]

/-- A prime ideal of $k[S]$ that contains the $χ^u$ with `u ≠ 0` is maximal. -/
theorem isMaximal_of_forall_single_mem {p : Ideal k[S]} [p.IsPrime]
    (hp : ∀ u ≠ 0, (single u 1 : k[S]) ∈ p) : p.IsMaximal := by
  have h1 (a : k[S]) :
      ∃ c : k, Ideal.Quotient.mk p a = Ideal.Quotient.mk p (algebraMap k k[S] c) := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by simp only [map_add, hc, hd]⟩
    | single u c =>
      by_cases hu : u = 0
      · exact ⟨c, by simp [hu]⟩
      · refine ⟨0, ?_⟩
        rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
        have h2 : (single u c : k[S]) = algebraMap k k[S] c * single u 1 := by
          simp [single_mul_single]
        exact h2 ▸ p.mul_mem_left _ (hp u hu)
  refine Ideal.Quotient.maximal_of_isField _ ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, hc⟩ := h1 a
  have hc0 : c ≠ 0 := by rintro rfl; exact ha (by simp [hc])
  exact ⟨Ideal.Quotient.mk p (algebraMap k k[S] c⁻¹), by
    rw [hc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]⟩

end AddMonoidAlgebra
