/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/TwoCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Algebra.Group.End

/-!
# The 2-category of categories fibred in groupoids

The objects are the categories over `𝒞` whose structure functor is fibred in groupoids, the
1-morphisms the functors `G` over `𝒞`, and the 2-morphisms the transformations `t` with
`p'(t_x) = 𝟙 (p x)` for every object `x` ([Stacks, Tag 02XS]). -/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞]

-- intended to be used with explicit universe parameters
set_option linter.checkUnivs false in
/-- The 2-category of categories fibred in groupoids over `𝒞`: the full sub-2-category of the
2-category of categories over `𝒞`. Its 1-morphisms are the functors over `𝒞`, and its 2-morphisms
are the natural transformations with vertical components. -/
@[stacks 02XS]
abbrev CatFiberedInGroupoids (𝒞 : Type u₁) [Category.{v₁} 𝒞] :=
  Bicategory.InducedBicategory (BasedCategory.{v₂, u₂} 𝒞)
    (Subtype.val (p := fun 𝒳 : BasedCategory.{v₂, u₂} 𝒞 ↦ 𝒳.p.IsFiberedInGroupoids))

namespace CatFiberedInGroupoids

/-- A category over `𝒞` whose structure functor is fibred in groupoids, viewed as an object of
the 2-category of categories fibred in groupoids over `𝒞`. -/
abbrev mk (𝒳 : BasedCategory.{v₂, u₂} 𝒞) (h : 𝒳.p.IsFiberedInGroupoids) :
    CatFiberedInGroupoids.{v₁, v₂, u₁, u₂} 𝒞 :=
  ⟨𝒳, h⟩

end CatFiberedInGroupoids

end CategoryTheory
