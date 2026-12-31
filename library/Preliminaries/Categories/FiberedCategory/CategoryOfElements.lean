/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/SliceAsElements.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp

/-!
# Isomorphisms in a category of elements

Let `G` be a presheaf of sets on a category `𝒞`. The objects of its category of elements are the
pairs of an object `U` and an element of `G(U)`. A morphism is determined by its image in `𝒞`, and
an isomorphism in `𝒞` that maps one element to the other is an isomorphism of the category of
elements.

## Main results

* `CategoryTheory.PresheafOfCategories.elements_hom_ext`: a morphism is determined by its image in
  `𝒞`
* `CategoryTheory.PresheafOfCategories.elementsIsoOfBaseIso`: the isomorphism given by an
  isomorphism in `𝒞`

## References

* [Stacks Project, Tag 02XV](https://stacks.math.columbia.edu/tag/02XV)
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.PresheafOfCategories

universe v u a

variable {C : Type u} [Category.{v} C]

/-- A morphism of the category of elements of a presheaf of sets is determined by its base: its
second component lives in a discrete category, so it is unique once the base is fixed. -/
lemma elements_hom_ext {G : Cᵒᵖ ⥤ Type a}
    {Z W : (presheafOfCategories (G ⋙ typeToCat)).obj} (u w : Z ⟶ W)
    (h : u.base = w.base) : u = w := by
  obtain ⟨ub, uf⟩ := u
  obtain ⟨wb, wf⟩ := w
  change ub = wb at h
  subst h
  congr 1
  exact Discrete.hom_eq

/-- The isomorphism in the category of elements of a presheaf of sets given by an isomorphism of `𝒞`
that maps the second element to the first. -/
def elementsIsoOfBaseIso {G : Cᵒᵖ ⥤ Type a}
    {Z W : (presheafOfCategories (G ⋙ typeToCat)).obj} (e : Z.base ≅ W.base)
    (h : Z.fiber.as = G.map (Quiver.Hom.op e.hom) W.fiber.as) : Z ≅ W where
  hom := ⟨e.hom, Discrete.eqToHom h⟩
  inv := ⟨e.inv, Discrete.eqToHom (by
    change W.fiber.as = G.map (Quiver.Hom.op e.inv) Z.fiber.as
    rw [h, ← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id,
      Functor.map_id_apply])⟩
  hom_inv_id := elements_hom_ext _ _ (show e.hom ≫ e.inv = 𝟙 Z.base from e.hom_inv_id)
  inv_hom_id := elements_hom_ext _ _ (show e.inv ≫ e.hom = 𝟙 W.base from e.inv_hom_id)

end CategoryTheory.PresheafOfCategories

end
