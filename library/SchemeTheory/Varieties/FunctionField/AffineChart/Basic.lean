/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.Schemes.SpecRestriction.Defs
import SchemeTheory.Schemes.SpecRestriction

/-!
# The range of an affine chart
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {A : CommRingCat.{u}}

section

variable (j : Spec A ⟶ X)

theorem top_le_preimage_opensRange [IsOpenImmersion j] : ⊤ ≤ j ⁻¹ᵁ j.opensRange :=
  fun x _ ↦ ⟨x, rfl⟩

instance isIso_appSpec_opensRange [IsOpenImmersion j] :
    IsIso (j.appSpec j.opensRange j.top_le_preimage_opensRange) := by
  have : IsIso (j.app j.opensRange) := j.isIso_app _ le_rfl
  have : IsIso (homOfLE j.top_le_preimage_opensRange) :=
    ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [appSpec, appLE]
  infer_instance

end

variable [IsIntegral X] [Nontrivial A] (j : Spec A ⟶ X) [IsOpenImmersion j]

instance nonempty_opensRange_spec : Nonempty j.opensRange :=
  ⟨⟨_, ⟨Classical.arbitrary _, rfl⟩⟩⟩

end AlgebraicGeometry.Scheme.Hom
