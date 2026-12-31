/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Subobject/Limits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.Subobject.Basic

/-!
# Images, preimages and kernels of subobjects
-/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

namespace Subobject

variable {X Y : C}

/-- The image of the largest subobject under `f` is the image of `f`. -/
lemma exists_obj_top [HasImages C] (f : X ⟶ Y) : («exists» f).obj ⊤ = imageSubobject f := by
  rw [← mk_eq_top_of_isIso (𝟙 X), exists_mk_eq_imageSubobject, Category.id_comp]

/-- The image of `x ≫ φ` is the image under `φ` of the image of `x`. -/
lemma imageSubobject_comp_eq_exists [HasImages C] [HasPullbacks C] {Z : C} (x : X ⟶ Y)
    (φ : Y ⟶ Z) : imageSubobject (x ≫ φ) = («exists» φ).obj (imageSubobject x) := by
  rw [← exists_obj_top, exists_comp, exists_obj_top]

/-- The image under `f` of the kernel of `f` is zero. -/
lemma exists_kernelSubobject [HasZeroMorphisms C] [HasZeroObject C] [HasImages C] (f : X ⟶ Y)
    [HasKernel f] : («exists» f).obj (kernelSubobject f) = ⊥ := by
  rw [exists_eq_imageSubobject, kernelSubobject_arrow_comp, imageSubobject_zero]

/-- The kernel of `f` lies in the preimage of every subobject. -/
lemma kernelSubobject_le_pullback [HasZeroMorphisms C] [HasZeroObject C] [HasImages C]
    [HasPullbacks C] (f : X ⟶ Y) [HasKernel f] (Y' : Subobject Y) :
    kernelSubobject f ≤ (pullback f).obj Y' :=
  (exists_le_iff_le_pullback f _ _).1 (by rw [exists_kernelSubobject]; exact bot_le)

/-- The preimage of the zero subobject under `f` is the kernel of `f`. -/
lemma pullback_bot [HasZeroMorphisms C] [HasZeroObject C] [HasImages C] [HasPullbacks C]
    (f : X ⟶ Y) [HasKernel f] : (pullback f).obj ⊥ = kernelSubobject f :=
  le_antisymm (le_kernelSubobject f _ (by rw [← (isPullback f ⊥).w, bot_arrow, comp_zero]))
    (kernelSubobject_le_pullback f ⊥)

/-- The image of an epimorphism in a balanced category is the largest subobject. -/
lemma imageSubobject_eq_top_of_epi [HasImages C] [Balanced C] (f : X ⟶ Y) [Epi f] :
    imageSubobject f = ⊤ :=
  have : Epi (image.ι f) := epi_of_epi_fac (image.fac f)
  (isIso_iff_mk_eq_top _).1 (isIso_of_mono_of_epi _)

/-- The kernel of a monomorphism is the zero subobject. -/
lemma kernelSubobject_eq_bot_of_mono [HasZeroMorphisms C] [HasZeroObject C] (f : X ⟶ Y)
    [HasKernel f] [Mono f] : kernelSubobject f = ⊥ :=
  mk_eq_bot_iff_zero.2 (kernel.ι_of_mono f)

end Subobject

end CategoryTheory
