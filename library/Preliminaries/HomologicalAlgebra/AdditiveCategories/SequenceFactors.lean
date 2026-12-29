/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Finite sums of morphisms through a sequence

Let `A 0 ⟶ A 1 ⟶ ⋯` be a sequence in a preadditive category with compatible morphisms to `X`.  A
finite sum of morphisms that factor through terms of the sequence factors through one term.

## Main results

* `CategoryTheory.Preadditive.exists_sum_comp_eq_comp`: the factorization.
-/

public section

namespace CategoryTheory.Preadditive

/-- Let `c k : A k ⟶ X` be compatible with the transition morphisms `s k`.  A finite sum of
morphisms `H ⟶ A (n i) ⟶ X` factors through one of the `c k`. -/
theorem exists_sum_comp_eq_comp {C : Type*} [Category* C] [Preadditive C] (A : ℕ → C)
    (s : ∀ k, A k ⟶ A (k + 1)) {X H : C} (c : ∀ k, A k ⟶ X) (hc : ∀ k, c k = s k ≫ c (k + 1))
    {ι : Type*} (S : Finset ι) (n : ι → ℕ) (y : ∀ i, H ⟶ A (n i)) :
    ∃ (K : ℕ) (g : H ⟶ A K), ∑ i ∈ S, y i ≫ c (n i) = g ≫ c K := by
  classical
  have htrans : ∀ k K, k ≤ K → ∃ t : A k ⟶ A K, c k = t ≫ c K := by
    intro k K hkK
    induction K, hkK using Nat.le_induction with
    | base => exact ⟨𝟙 _, by simp⟩
    | succ K _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t ≫ s K, by rw [ht, hc K, Category.assoc]⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert j S hj ih =>
    obtain ⟨K, g, hg⟩ := ih
    obtain ⟨t₁, ht₁⟩ := htrans K (max K (n j)) (le_max_left _ _)
    obtain ⟨t₂, ht₂⟩ := htrans (n j) (max K (n j)) (le_max_right _ _)
    refine ⟨max K (n j), y j ≫ t₂ + g ≫ t₁, ?_⟩
    rw [Finset.sum_insert hj, hg, Preadditive.add_comp, Category.assoc, Category.assoc,
      ← ht₁, ← ht₂]

end CategoryTheory.Preadditive
