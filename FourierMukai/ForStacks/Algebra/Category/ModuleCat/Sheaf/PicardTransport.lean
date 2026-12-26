/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PicardTransport

/-!
# Invertible modules under an equivalence of categories of modules

An equivalence between the categories of modules of two ringed sites that commutes with tensor
products and structure sheaves preserves and reflects invertible modules.

## Main results

* `Stacks.SheafOfModules.Picard.isInvertible_functor_obj_iff`

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

public section

open CategoryTheory

namespace Stacks.SheafOfModules.Picard

universe w v₁ u₁ v₂ u₂

open Stacks.SheafOfModules.TensorSheafification (structureRingPresheaf structureSheaf)

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  (O₁ : C₁ᵒᵖ ⥤ CommRingCat.{w}) (hO₁ : Presheaf.IsSheaf J₁ (structureRingPresheaf O₁))
  [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J₁ AddCommGrpCat.{w}]
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  (O₂ : C₂ᵒᵖ ⥤ CommRingCat.{w}) (hO₂ : Presheaf.IsSheaf J₂ (structureRingPresheaf O₂))
  [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J₂ AddCommGrpCat.{w}]

/-- An equivalence of categories of modules that commutes with tensor products and structure
sheaves preserves and reflects invertible modules. -/
theorem isInvertible_functor_obj_iff
    (E : SheafOfModules.{w} (structureSheaf O₁ hO₁) ≌ SheafOfModules.{w} (structureSheaf O₂ hO₂))
    (hunit : UnitIso O₁ hO₁ O₂ hO₂ E.functor) (hten : TensorIso O₁ hO₁ O₂ hO₂ E.functor)
    (L : SheafOfModules.{w} (structureSheaf O₁ hO₁)) :
    IsInvertible O₂ hO₂ (E.functor.obj L) ↔ IsInvertible O₁ hO₁ L := by
  refine ⟨fun h ↦ ?_, isInvertible_map_obj O₁ hO₁ O₂ hO₂ E.functor hunit hten L⟩
  obtain ⟨N, ⟨e⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit (E.functor.obj L)).1 h
  refine (isInvertible_iff_exists_tensor_iso_unit L).2 ⟨E.inverse.obj N, ⟨E.functor.preimageIso ?_⟩⟩
  exact hten L _ ≪≫ (((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨O₂, Presheaf.isSheaf_of_isSheaf_comp _ O₂ (forget₂ CommRingCat RingCat) hO₂⟩).obj
      (E.functor.obj L)).mapIso (E.counitIso.app N)) ≪≫ e ≪≫ hunit.symm

end Stacks.SheafOfModules.Picard
