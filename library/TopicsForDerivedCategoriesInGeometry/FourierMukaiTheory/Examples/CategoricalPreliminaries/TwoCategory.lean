/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.TwoCategory.Translation
public import TriangulatedCategories.TwoCategory.Triangulated

/-!
# The 2-categories of categories with translation and of triangulated categories

Identities are transadjunctions and transequivalences, that is adjunctions and equivalences in the
2-category `Trans` of categories with translation ([GL26, Definition B.3]).  They and the
adjunctions between categories with the identity translation satisfy the equivalent conditions for
an adjunction of categories to be one of `Trans` ([GL26, Lemma B.4]), and the 2-category `Triang` of
triangulated categories ([GL26, Definition B.8]) has an object and adjunctions.

## Main results

* `DCAG.Examples.nonempty_transadjunction_transequivalence_id_catWithTranslation`:
  the identity of any category with a translation that is an autoequivalence is a transadjunction
  and a transequivalence.
* `DCAG.Examples.isAdjunctionInTrans_id`: the identity adjunction is one in `Trans`
  (`IsAdjunctionInTrans`).
* `DCAG.Examples.nonempty_transadjunction_transequivalence_id_transCat`: the identity of any object
  of `Trans`, with any endofunctor as translation, is a transadjunction and a transequivalence.
* `DCAG.Examples.isAdjunctionInTrans_ofId`: every adjunction between categories with the identity
  translation is one in `Trans`.
* `DCAG.Examples.nonempty_triangCat`: the homotopy category
  of cochain complexes of abelian groups is a triangulated category, an object of `Triang`.
* `DCAG.Examples.nonempty_adjunction_triangCat`: the
  identity 1-morphism of an object of `Triang` is left adjoint to itself in `Triang`.

## References

* [GL26] Definitions B.3 and B.8, Lemma B.4.
-/

public section

universe v u

namespace DCAG.Examples

open DCAG.CategoricalPreliminaries

section Translation

open DCAG.CategoricalPreliminaries.Trans
open CategoryTheory Category Functor Bicategory

/-- Non-vacuity of Definition B.3 in the 2-category of [GL26]: the identity of any category with
translation is a transadjunction and a transequivalence. -/
theorem nonempty_transadjunction_transequivalence_id_catWithTranslation (X : CatWithTranslation.{v,
    u}) : Nonempty (CatWithTranslation.Transadjunction (𝟙 X) (𝟙 X)) ∧ Nonempty
  (CatWithTranslation.Transequivalence X X) := ⟨⟨Bicategory.Adjunction.id X⟩,
  ⟨Bicategory.Equivalence.id X⟩⟩

/-- Non-vacuity of `IsAdjunctionInTrans` (condition (5) of Lemma B.4): the identity
1-morphism of any object of `Trans` is adjoint to itself in `Trans`, with unit and counit
those of `Adjunction.id`. -/
theorem isAdjunctionInTrans_id (X : TransCat.{v, u}) :
    IsAdjunctionInTrans (𝟙 X) (𝟙 X) Adjunction.id :=
  ⟨Bicategory.Adjunction.id X, rfl, rfl⟩

/-- Non-vacuity of Definition B.3: the identity of any object of `Trans` is a transadjunction
and a transequivalence. -/
theorem nonempty_transadjunction_transequivalence_id_transCat (X : TransCat.{v, u}) :
    Nonempty (Transadjunction (𝟙 X) (𝟙 X)) ∧ Nonempty (Transequivalence X X) :=
  ⟨⟨Bicategory.Adjunction.id X⟩, ⟨Bicategory.Equivalence.id X⟩⟩

/-- Non-vacuity of the hypotheses of Lemma B.4 in a non-trivial case: any adjunction
between categories with the identity translation, with the trivial `ξ`, `ζ`, is an
adjunction in `Trans`. -/
theorem isAdjunctionInTrans_ofId {C C' : Type u} [Category.{v} C] [Category.{v} C']
    {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) :
    IsAdjunctionInTrans (Hom.of (T := 𝟭 C) (T' := 𝟭 C') F (Iso.refl F))
      (Hom.of (T := 𝟭 C') (T' := 𝟭 C) G (Iso.refl G)) adj := by
  refine ((areMates_tfae adj (T := 𝟭 C) (T' := 𝟭 C') (Iso.refl F) (Iso.refl G)).out 3 5).1 ?_
  intro c
  simp

end Translation

section Triangulated

open DCAG.CategoricalPreliminaries.Triang
open CategoryTheory Category Functor Bicategory Limits Pretriangulated

/-- Non-vacuity of Definition B.8: the homotopy category of cochain complexes of abelian groups
is a triangulated category, an object of `Triang`. -/
theorem nonempty_triangCat : Nonempty TriangCat.{0, 1} :=
  ⟨TriangCat.of (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ))⟩

/-- Non-vacuity of Definition B.9: the identity 1-morphism of an object of `Triang` is left
adjoint to itself in `Triang`. -/
theorem nonempty_adjunction_triangCat (X : TriangCat.{v, u}) :
    Nonempty (Bicategory.Adjunction (𝟙 X) (𝟙 X)) :=
  ⟨Bicategory.Adjunction.id X⟩

end Triangulated

end DCAG.Examples
