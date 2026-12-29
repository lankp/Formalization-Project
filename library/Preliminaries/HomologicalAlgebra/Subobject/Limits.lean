/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Subobject/Limits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.Subobject.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
import Preliminaries.Tags.StacksAttribute

/-! ## Images, kernels and `Subobject.exists`.

The section `Own lemmas` at the end computes `Subobject.exists f` and `Subobject.pullback f` on
`⊤`, on the image of `f` and on the kernel of `f`, characterises the identity
`(m ∘ e)(X') = Im(m ∘ e) ⊓ Z'` for a strong epi–mono composite (`exists_comp_eq_inf_iff`), and
records how `Subobject.exists` of an isomorphism interacts with images and intersections.
The image-subobject API it builds on (`Subobject.exists_eq_imageSubobject`,
`Subobject.sup_eq_imageSubobject`, `Subobject.pullback_kernelSubobject`,
`Limits.imageSubobject_comp_of_strongEpi`, ...) is mathlib#42759, which mathlib now contains;
the temporary port of it that used to live here has been removed.
-/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

/-! ### Own lemmas -/

namespace Subobject

variable {X Y : C}

/-- `f(X)`, the image of the top subobject under `exists f`, is the image of `f`. -/
lemma exists_obj_top [HasImages C] (f : X ⟶ Y) : («exists» f).obj ⊤ = imageSubobject f := by
  rw [← mk_eq_top_of_isIso (𝟙 X), exists_mk_eq_imageSubobject, Category.id_comp]

/-- `Im(x ≫ φ) = φ(Im x)`. -/
lemma imageSubobject_comp_eq_exists [HasImages C] [HasPullbacks C] {Z : C} (x : X ⟶ Y)
    (φ : Y ⟶ Z) : imageSubobject (x ≫ φ) = («exists» φ).obj (imageSubobject x) := by
  rw [← exists_obj_top, exists_comp, exists_obj_top]

/-- `f(Ker f) = 0`. -/
lemma exists_kernelSubobject [HasZeroMorphisms C] [HasZeroObject C] [HasImages C] (f : X ⟶ Y)
    [HasKernel f] : («exists» f).obj (kernelSubobject f) = ⊥ := by
  rw [exists_eq_imageSubobject, kernelSubobject_arrow_comp, imageSubobject_zero]

/-- `Ker f ⊆ f⁻¹(Y')` for every subobject `Y'` of the target. -/
lemma kernelSubobject_le_pullback [HasZeroMorphisms C] [HasZeroObject C] [HasImages C]
    [HasPullbacks C] (f : X ⟶ Y) [HasKernel f] (Y' : Subobject Y) :
    kernelSubobject f ≤ (pullback f).obj Y' :=
  (exists_le_iff_le_pullback f _ _).1 (by rw [exists_kernelSubobject]; exact bot_le)

/-- The preimage of `⊥` under `f` is the kernel of `f`. -/
lemma pullback_bot [HasZeroMorphisms C] [HasZeroObject C] [HasImages C] [HasPullbacks C]
    (f : X ⟶ Y) [HasKernel f] : (pullback f).obj ⊥ = kernelSubobject f :=
  le_antisymm (le_kernelSubobject f _ (by rw [← (isPullback f ⊥).w, bot_arrow, comp_zero]))
    (kernelSubobject_le_pullback f ⊥)

/-- In a balanced category, an epimorphism has image `⊤`. -/
lemma imageSubobject_eq_top_of_epi [HasImages C] [Balanced C] (f : X ⟶ Y) [Epi f] :
    imageSubobject f = ⊤ :=
  have : Epi (image.ι f) := epi_of_epi_fac (image.fac f)
  (isIso_iff_mk_eq_top _).1 (isIso_of_mono_of_epi _)

/-- A monomorphism has kernel `⊥`. -/
lemma kernelSubobject_eq_bot_of_mono [HasZeroMorphisms C] [HasZeroObject C] (f : X ⟶ Y)
    [HasKernel f] [Mono f] : kernelSubobject f = ⊥ :=
  mk_eq_bot_iff_zero.2 (kernel.ι_of_mono f)

end Subobject

end CategoryTheory
