/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Limits/Shapes/BinaryBiproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms to and from binary biproducts

## References

* [Stacks Project, Tag 0101](https://stacks.math.columbia.edu/tag/0101)
* [Stacks Project, Tag 0102](https://stacks.math.columbia.edu/tag/0102)
* [Stacks Project, Tag 09QG](https://stacks.math.columbia.edu/tag/09QG)
-/

@[expose] public section

add_to_stacks 0101 CategoryTheory.Limits.biprodIso
add_to_stacks 0102 CategoryTheory.Limits.biprod
add_to_stacks 0102 CategoryTheory.Limits.biprod.inl_fst
add_to_stacks 0102 CategoryTheory.Limits.biprod.inl_snd
add_to_stacks 0102 CategoryTheory.Limits.biprod.inr_snd
add_to_stacks 0102 CategoryTheory.Limits.biprod.inr_fst
add_to_stacks 09QG CategoryTheory.Limits.kernelBiprodFstIso
add_to_stacks 09QG CategoryTheory.Limits.cokernelBiproductιIso

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

namespace Limits

/-- The composition of `(f, g) : V ⟶ W ⊞ X` with `h ⊞ k` is `(f ≫ h, g ≫ k)`. -/
@[reassoc (attr := simp)]
theorem biprod.lift_map {V W X Y Z : C} [HasBinaryBiproduct W X] [HasBinaryBiproduct Y Z]
    (f : V ⟶ W) (g : V ⟶ X) (h : W ⟶ Y) (k : X ⟶ Z) :
    biprod.lift f g ≫ biprod.map h k = biprod.lift (f ≫ h) (g ≫ k) := by
  ext <;> simp

/-- The composition of `f` with `(g, h) : W ⟶ X ⊞ Y` is `(f ≫ g, f ≫ h)`. -/
@[simp, reassoc]
theorem biprod.comp_lift {V W X Y : C} [HasBinaryBiproduct X Y] (f : V ⟶ W) (g : W ⟶ X)
    (h : W ⟶ Y) : f ≫ biprod.lift g h = biprod.lift (f ≫ g) (f ≫ h) := by
  ext <;> simp

/-- The composition of `h ⊞ k` with the morphism `Y ⊞ Z ⟶ V` given by `f` and `g` is given by
`h ≫ f` and `k ≫ g`. -/
@[simp, reassoc]
theorem biprod.map_desc {V W X Y Z : C} [HasBinaryBiproduct W X] [HasBinaryBiproduct Y Z]
    (h : W ⟶ Y) (k : X ⟶ Z) (f : Y ⟶ V) (g : Z ⟶ V) :
    biprod.map h k ≫ biprod.desc f g = biprod.desc (h ≫ f) (k ≫ g) := by
  ext <;> simp

/-- The composition of the morphism `X ⊞ Y ⟶ W` given by `f` and `g` with `h` is given by `f ≫ h`
and `g ≫ h`. -/
@[simp, reassoc]
theorem biprod.desc_comp {V W X Y : C} [HasBinaryBiproduct X Y] (f : X ⟶ W) (g : Y ⟶ W)
    (h : W ⟶ V) : biprod.desc f g ≫ h = biprod.desc (f ≫ h) (g ≫ h) := by
  ext <;> simp

end Limits

end CategoryTheory
