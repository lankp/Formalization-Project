/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.TStructure.FinitelyBuilt

/-!
# Bounded objects and their cohomology in a triangulated subcategory

An object `X` which is bounded for a t-structure is a finite iterated extension of shifts of its
cohomology objects.  Hence a triangulated subcategory contains `X` if it contains the cohomology of
`X`; and if it contains `X` and all cohomology objects of `X` but one, it contains the last one.

## Main results

* `CategoryTheory.Triangulated.TStructure.prop_of_bounded_of_forall_cohomology`: the object from its
  cohomology.
* `CategoryTheory.Triangulated.TStructure.prop_cohomology_of_bounded_of_forall_ne`: one cohomology
  object from the object and the other ones.

## Tags

t-structure, truncation, cohomology, triangulated subcategory
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Pretriangulated

variable {C : Type*} [Category* C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {X : C}

/-- If a triangulated subcategory contains the cohomology objects of `X` in the degrees `≤ n`, and
`X` is bounded below, then it contains the truncation of `X` in the degrees `≤ n`. -/
private theorem prop_truncLE_of_forall_le {a n : ℤ} (ha : t.IsGE X a)
    (h : ∀ i ≤ n, P ((t.cohomology i).obj X)) : P ((t.truncLE n).obj X) := by
  obtain hn | hn := lt_or_ge n a
  · have := t.isGE_of_ge X (n + 1) a (by lia)
    exact P.prop_of_isZero (t.isZero_truncLE_obj_of_isGE _ (n + 1) rfl X)
  have key (m : ℕ) (hm : a - 1 + m ≤ n) : P ((t.truncLE (a - 1 + m)).obj X) := by
    induction m with
    | zero => exact P.prop_of_isZero (t.isZero_truncLE_obj_of_isGE _ a (by simp) X)
    | succ m ih =>
      obtain ⟨f, g, d, hT⟩ := t.exists_distinguished_truncLE_cohomology X (a - 1 + m)
        (a - 1 + (m + 1 : ℕ)) (by push_cast; lia)
      exact P.ext_of_isTriangulatedClosed₂ _ hT (ih (by push_cast at hm; lia))
        (P.le_shift _ _ (h _ hm))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = a - 1 + m := ⟨(n - (a - 1)).toNat, by lia⟩
  exact key m le_rfl

/-- A triangulated subcategory `P` which contains the cohomology objects of an object `X`, bounded
for a t-structure, contains `X`: the object `X` is a finite iterated extension of shifts of its
cohomology objects. -/
theorem prop_of_bounded_of_forall_cohomology (hX : t.bounded X)
    (h : ∀ i, P ((t.cohomology i).obj X)) : P X := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hX
  exact P.prop_of_iso (asIso ((t.truncLEι b).app X))
    (t.prop_truncLE_of_forall_le P ha fun i _ ↦ h i)

/-- If a triangulated subcategory contains an object `X`, bounded for a t-structure, and all its
cohomology objects except possibly the one in degree `n`, then it contains that one. -/
theorem prop_cohomology_of_bounded_of_forall_ne (hX : t.bounded X) (hP : P X) {n : ℤ}
    (h : ∀ i ≠ n, P ((t.cohomology i).obj X)) : P ((t.cohomology n).obj X) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hX
  have key (m : ℕ) : P ((t.truncLE (max n b - m)).obj X) ∨ max n b - m < n := by
    induction m with
    | zero =>
      have : t.IsLE X (max n b - (0 : ℕ)) := t.isLE_of_le X b _ (by simp)
      exact .inl (P.prop_of_iso (asIso ((t.truncLEι (max n b - (0 : ℕ))).app X)).symm hP)
    | succ m ih =>
      obtain hm | hm := lt_or_ge (max n b - (m + 1 : ℕ)) n
      · exact .inr hm
      obtain ⟨f, g, d, hT⟩ := t.exists_distinguished_truncLE_cohomology X (max n b - (m + 1 : ℕ))
        (max n b - m) (by push_cast; lia)
      exact .inl (P.ext_of_isTriangulatedClosed₁ _ hT (ih.resolve_right (by push_cast at hm; lia))
        (P.le_shift _ _ (h _ (by push_cast at hm; lia))))
  have h₁ : P ((t.truncLE n).obj X) := by
    simpa using (key (max n b - n).toNat).resolve_right (by lia)
  obtain ⟨f, g, d, hT⟩ := t.exists_distinguished_truncLE_cohomology X (n - 1) n (by lia)
  exact (P.prop_shift_iff_of_isStableUnderShift _ (-n)).1 (P.ext_of_isTriangulatedClosed₃ _ hT
    (t.prop_truncLE_of_forall_le P ha fun i hi ↦ h i (by lia)) h₁)

end CategoryTheory.Triangulated.TStructure
