/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda

/-!
# The Yoneda lemma for objects with a property

Let `P` be a property of the objects of a category `C`.  Two objects `A` and `A'` with the property
`P` are isomorphic if there are bijections `Hom(E, A) ≃ Hom(E, A')`, natural in the objects `E` with
the property `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.isoOfHomEquiv`: the isomorphism `A ≅ A'`.

## References

* [Stacks Project, Tag 001P](https://stacks.math.columbia.edu/tag/001P)
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {P : ObjectProperty C} {A A' : C}

/-- Objects `A` and `A'` with a property `P` are isomorphic if there are bijections
`Hom(E, A) ≃ Hom(E, A')`, natural in the objects `E` with the property `P`: Mathlib's `Yoneda.ext`
in the full subcategory of these objects ([Stacks, Tag 001P]). -/
def isoOfHomEquiv (hA : P A) (hA' : P A') (e : ∀ E, P E → ((E ⟶ A) ≃ (E ⟶ A')))
    (he : ∀ {E' E : C} (hE' : P E') (hE : P E) (x : E' ⟶ E) (g : E ⟶ A),
      e E' hE' (x ≫ g) = x ≫ e E hE g) : A ≅ A' :=
  P.ι.mapIso <| Yoneda.ext (⟨A, hA⟩ : P.FullSubcategory) ⟨A', hA'⟩
    (fun {E} g ↦ homMk (e E.obj E.property g.hom))
    (fun {E} g ↦ homMk ((e E.obj E.property).symm g.hom))
    (fun {E} g ↦ hom_ext _ ((e E.obj E.property).symm_apply_apply g.hom))
    (fun {E} g ↦ hom_ext _ ((e E.obj E.property).apply_symm_apply g.hom))
    fun {E E'} x g ↦ hom_ext _ (he E'.property E.property x.hom g.hom)

/-- The bijections that define `isoOfHomEquiv` are composition with it. -/
theorem comp_isoOfHomEquiv_hom (hA : P A) (hA' : P A') (e : ∀ E, P E → ((E ⟶ A) ≃ (E ⟶ A')))
    (he : ∀ {E' E : C} (hE' : P E') (hE : P E) (x : E' ⟶ E) (g : E ⟶ A),
      e E' hE' (x ≫ g) = x ≫ e E hE g) {E : C} (hE : P E) (g : E ⟶ A) :
    g ≫ (isoOfHomEquiv hA hA' e he).hom = e E hE g :=
  (he hE hA g (𝟙 A)).symm.trans (congrArg (e E hE) (Category.comp_id g))

end CategoryTheory.ObjectProperty
