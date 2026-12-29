/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Adjoint functors that are equivalences

## Main results

* `CategoryTheory.Adjunction.isEquivalence_left_iff`: a left adjoint is an equivalence if and only
  if it and its right adjoint are fully faithful.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

/-- A left adjoint is an equivalence of categories if and only if it and its right adjoint are fully
faithful. -/
theorem isEquivalence_left_iff (adj : L ⊣ R) :
    L.IsEquivalence ↔ (L.Full ∧ L.Faithful) ∧ R.Full ∧ R.Faithful := by
  refine ⟨fun _ ↦ ?_, fun ⟨⟨_, _⟩, _, _⟩ ↦ adj.toEquivalence.isEquivalence_functor⟩
  have := adj.isEquivalence_right_of_isEquivalence_left
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

end CategoryTheory.Adjunction
