/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/Split.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# Split categories fibred in groupoids

A presheaf of groupoids `F : 𝒞ᵒᵖ ⥤ Grpd` has an associated category fibred in groupoids `𝒮_F ⥤ 𝒞`. A
category fibred in groupoids is split if it is isomorphic over `𝒞` to one of these.

## Main definitions

* `CategoryTheory.presheafOfGroupoids`: the category `𝒮_F` over `𝒞`

## References

* [Stacks Project, Tag 0049](https://stacks.math.columbia.edu/tag/0049)
* [Stacks Project, Tag 04TL](https://stacks.math.columbia.edu/tag/04TL)
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒮 : Type u₂} [Category.{v₂} 𝒮]

/-- The category `p_F : 𝒮_F ⥤ 𝒞` over `𝒞` of a presheaf of groupoids `F : 𝒞ᵒᵖ ⥤ Grpd`: that of the
presheaf of categories given by `F`. -/
@[stacks 04SU "(a) the category fibred in groupoids S_F attached to a presheaf of groupoids F"]
abbrev presheafOfGroupoids (F : 𝒞ᵒᵖ ⥤ Grpd.{v₂, u₂}) : BasedCategory 𝒞 :=
  presheafOfCategories (F ⋙ Grpd.forgetToCat)

end CategoryTheory
