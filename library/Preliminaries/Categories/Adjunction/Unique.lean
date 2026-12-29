/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Uniqueness of right adjoints along an isomorphism of left adjoints

For adjunctions `L₁ ⊣ R₁`, `L₂ ⊣ R₂` and an isomorphism `e : L₁ ≅ L₂`, there are two ways to compare
`R₁` with `R₂`: transport the first adjunction along `e` and use the uniqueness of the right adjoint
of `L₂` (Mathlib's `Adjunction.rightAdjointUniq`), or take the conjugate of `e⁻¹` (Mathlib's
`conjugateEquiv`).  They agree.

## Main results

* `CategoryTheory.Adjunction.rightAdjointUniq_ofNatIsoLeft_hom`: the two comparisons agree.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- The comparison `R₁ ⟶ R₂` of the right adjoints of the isomorphic functors `L₁`, `L₂`, defined by
the uniqueness of right adjoints, is the conjugate of the inverse isomorphism `L₂ ⟶ L₁`. -/
theorem rightAdjointUniq_ofNatIsoLeft_hom (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₁ ≅ L₂) :
    ((adj₁.ofNatIsoLeft e).rightAdjointUniq adj₂).hom = conjugateEquiv adj₁ adj₂ e.inv := by
  ext d
  apply (adj₂.homEquiv _ _).symm.injective
  simp [Adjunction.homEquiv_counit, conjugateEquiv_apply_app, Adjunction.ofNatIsoLeft]

end CategoryTheory.Adjunction
