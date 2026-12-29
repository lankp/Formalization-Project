/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/SliceAsElements.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
# A slice of a category is the category of elements of a representable presheaf

Let `𝒞` be a category and `X` an object of it. The slice `𝒞/X`, with its projection
`CategoryTheory.Over.forget X`, is the category of elements (Stacks 02XV applied to the presheaf
of discrete categories `yoneda.obj X ⋙ typeToCat`) of the representable presheaf of `X`: both have
objects the pairs `(V, s : V ⟶ X)`, and both have for morphisms the factorizations. More
generally, for `g : A ⟶ X` the relocalization functor `CategoryTheory.Over.map g : 𝒞/A ⥤ 𝒞/X`
is, as a category over `𝒞/X`, the category of elements of the presheaf on `𝒞/X` represented by
`A/X`.

Both statements are equivalences in the 2-category of categories over the base, in the sense of
`DCAG.RepresentableFibered.EquivalenceOver`, so they are exactly what the representability
predicates of Stacks 04SV and Stacks 02ZW quantify over: they turn
`DCAG.RepresentableFibered.RepresentableBy p X`, which compares `p` with `Over.forget X`, into a
comparison of `p` with the category of elements of a presheaf, and they exhibit the big site of
an object over a base as represented by that object.

## Main results

* `CategoryTheory.PresheafOfCategories.elements_hom_ext`: a morphism of a category of elements is
  determined by its base.
* `CategoryTheory.PresheafOfCategories.elementsIsoOfBaseIso`: an isomorphism of categories of
  elements from an isomorphism of the bases carrying one element to the other.

## Implementation notes

The forward functors are isomorphisms of categories on the nose: for `Over.forget X` both
composites are the identity by `rfl`, which is why the unit and the counit there are
`CategoryTheory.Iso.refl`. For `Over.map g` only one composite is, because an object `Z` of the
category of elements has `Z.base.hom` an arbitrary morphism to `X` while the round trip produces
`Over.mk (Z.fiber.as.left ≫ g)`, and `Z.fiber.as.left ≫ g = Z.base.hom` only propositionally
(`CategoryTheory.Over.w`). That is also why `elementsToOverMap_map_eq` — the statement that the
backward functor is strictly over `𝒞/X` — is a `CategoryTheory.Functor.ext` and not an `rfl`.

`over_hom_eq_conj` exists because the `eqToHom`-conjugated equation that
`CategoryTheory.Functor.ext` leaves behind cannot be rewritten with
`CategoryTheory.Over.eqToHom_left` in place: the goal mentions the projections `Z.base` and
`Z.fiber` of an object of the category of elements, and those are not type-correct at the
transparency at which `rw` re-elaborates its motive. Stating the step for abstract objects of
`𝒞/X` removes the projections from the goal and is the structural fix; no `set_option` is needed.

`CategoryTheory.PresheafOfCategories.overMapForgetEquivalenceOver` is the content of Stacks 03EH
that `map_eq_forget_iteratedSlice` in
`StacksFrontier/CategoryTheory/Sites/Localization/RelocalizationTriangle.lean` records as an
equality
of functors; it is derived here, rather than imported from there, because that module's import
closure is unrelated to this one.

## References

* [Stacks Project, Tag 02XV](https://stacks.math.columbia.edu/tag/02XV)
* [Stacks Project, Tag 03EH](https://stacks.math.columbia.edu/tag/03EH)
* [Stacks Project, Tag 04SV](https://stacks.math.columbia.edu/tag/04SV)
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

/-- An isomorphism of the category of elements of a presheaf of sets, from an isomorphism of the
two bases which carries the element named by the target to the element named by the source. -/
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
