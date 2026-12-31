/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/OfPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

import Preliminaries.Tags.StacksAttribute

/-!
# The fibred category of a presheaf of categories

For a presheaf of categories `F : 𝒞ᵒᵖ ⥤ Cat`, with `f^* = F(f)`, the category `𝒮_F` has as objects
the pairs `(U, x)` with `x` in `F(U)`, and as morphisms `(V, y) ⟶ (U, x)` the pairs of `f : V ⟶ U`
and `y ⟶ f^* x`. The projection `(U, x) ↦ U` makes it a fibred category over `𝒞` ([Stacks, Tag
02XV]). -/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

open Opposite Pseudofunctor
open scoped Pseudofunctor.CoGrothendieck

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞]

-- The construction itself is Mathlib's; what follows only wraps it as an object over `𝒞`
-- and checks it carries the source's objects, morphisms and composition.
add_to_stacks 02XV "the category `𝒮_F`" CategoryTheory.Pseudofunctor.CoGrothendieck
add_to_sga "4 XVII 2.2.12" CategoryTheory.Pseudofunctor.CoGrothendieck
add_to_stacks 02XV "the projection `p_F`" CategoryTheory.Pseudofunctor.CoGrothendieck.forget
add_to_sga "4 I 8.3.2" "more general" CategoryTheory.Pseudofunctor.CoGrothendieck.forget
add_to_stacks 02XV "`p_F` is a fibred category"
  CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
add_to_sga "4 VI 6.1.3" "Fiberedness clause"
  CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
add_to_sga "4 VI 7.1.4" "partial" CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
add_to_sga "4 XVII 2.2.12" "partial" CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
add_to_stacks 02XV "the strongly cartesian lift of `f`"
  CategoryTheory.Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift

/-- The category `𝒮_F` of a presheaf of categories `F : 𝒞ᵒᵖ ⥤ Cat`, as a category over `𝒞`. -/
@[stacks 02XV]
abbrev presheafOfCategories (F : 𝒞ᵒᵖ ⥤ Cat.{v₂, u₂}) : BasedCategory 𝒞 :=
  BasedCategory.ofFunctor (Pseudofunctor.CoGrothendieck.forget F.toPseudofunctor')

namespace PresheafOfCategories

attribute [local implicit_reducible] Functor.toPseudofunctor'
  pseudofunctorOfIsLocallyDiscrete Quiver.Hom.toLoc

variable (F : 𝒞ᵒᵖ ⥤ Cat.{v₂, u₂})

/-- The projection `𝒮_F ⥤ 𝒞` is a fibred category. -/
@[stacks 02XV, sga "4 VI 6.1.3" "strict functor case"]
instance isFibered : (presheafOfCategories F).p.IsFibered :=
  inferInstanceAs (Pseudofunctor.CoGrothendieck.forget F.toPseudofunctor').IsFibered

end PresheafOfCategories

end CategoryTheory
