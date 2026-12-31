/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/NatIsoSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The mate of the comparison of two left adjoints

If `L₁ ⊣ R` and `L₂ ⊣ R₂` are adjunctions and `R₂ ≅ R`, then `L₁ ≅ L₂`. The mate of this isomorphism
is the given isomorphism `R₂ ≅ R`.

## Main results

* `DCAG.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom`: the mate of `L₁ ≅ L₂` is `R₂ ≅ R`.
-/

@[expose] public section

open CategoryTheory

universe v₀ v₁ v₂ v₃ v₄ w u₀ u₁ u₂ u₃ u₄ v u

namespace DCAG.Mates

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]

/-- Let `L₁ ⊣ R` and `L₂ ⊣ R₂` be adjunctions and `e : R₂ ≅ R` an isomorphism. The mate of the
isomorphism `L₁ ≅ L₂` given by the uniqueness of left adjoints is `e`. -/
theorem conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom
    {L₁ L₂ : C₀ ⥤ C₁} {R R₂ : C₁ ⥤ C₀} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R₂) (e : R₂ ≅ R) :
    conjugateEquiv adj₂ adj₁
        (Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e)).hom = e.hom := by
  ext d
  simp only [conjugateEquiv_apply_app]
  rw [← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app]
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [Category.assoc, ← e.hom.naturality, ← Category.assoc,
    adj₂.right_triangle_components, Category.id_comp]

end DCAG.Mates

end
