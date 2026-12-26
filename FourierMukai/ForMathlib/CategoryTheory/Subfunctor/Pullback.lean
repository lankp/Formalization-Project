/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Subfunctors and cartesian squares

## Main results

* `CategoryTheory.Subfunctor.isPullback_of_range_eq_preimage`: a monomorphism whose range is the
  inverse image of a subfunctor is the base change of its inclusion.

## Tags

subfunctor, pullback
-/

universe u

open CategoryTheory.Limits

namespace CategoryTheory.Subfunctor

/-- Let `r : U ⟶ W` be a monomorphism of presheaves whose range is the inverse image of `G ⊆ Q`
under `i : W ⟶ Q`.  Then `U = W ×_Q G`. -/
theorem isPullback_of_range_eq_preimage {C : Type*} [Category* C] {U W Q : C ⥤ Type u} {r : U ⟶ W}
    [Mono r] {i : W ⟶ Q} {G : Subfunctor Q} (h : range r = G.preimage i) :
    ∃ i' : U ⟶ G.toFunctor, IsPullback r i' i G.ι := by
  have hle : range (r ≫ i) ≤ G := by rw [range_comp, h, image_le_iff]
  have : Mono (toRange r) := mono_of_mono_fac (toRange_ι r)
  have : IsIso (toRange r) := isIso_of_mono_of_epi _
  have hr : inv (toRange r) ≫ r = (range r).ι := by rw [IsIso.inv_comp_eq, toRange_ι]
  refine ⟨lift (r ≫ i) hle, ⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.fst (by
      rw [h, ← image_le_iff, ← range_comp, s.condition, range_comp, image_le_iff]
      exact fun _ x _ ↦ Subtype.prop _) ≫ inv (toRange r)) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m hm _ ↦ ?_⟩⟩
  · rw [Category.assoc, hr, lift_ι]
  · rw [← cancel_mono G.ι, Category.assoc, Category.assoc, lift_ι, reassoc_of% hr, lift_ι_assoc,
      s.condition]
  · rw [← cancel_mono r, hm, Category.assoc, hr, lift_ι]

end CategoryTheory.Subfunctor
