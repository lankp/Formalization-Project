/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Mates.AdjointTripleExtension
import FourierMukai.CategoricalPreliminaries.Mates.Double
import FourierMukai.CategoricalPreliminaries.TwoCategory.Translation
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates

/-!
# Examples of the structures of the theory of mates

The 2-category of categories gives two isomorphic double categories, the constant functors form an
adjoint triple, and the categories with translation carry the 2-cells of a 2-category.

## Main definitions

* `FourierMukai.Examples.constPullPseudofunctor`: the constant pullback pseudofunctor.

## Main results

* `FourierMukai.Examples.nonempty_doubleIso_lAdj_rAdj_cat`: an isomorphism of double categories.
* `FourierMukai.Examples.isAdjointTriple_const`: an adjoint triple.
* `FourierMukai.Examples.mateUnitCounitSquares_id`: the unit and counit squares of the identity
  adjunction.
* `FourierMukai.Examples.exists_twoCellData_isBicategory`: data of 2-cells that satisfy the axioms
  of a bicategory.

## References

* [GL26] Lemma 7.8, Remark 7.23 and Lemma B.2.
-/

open CategoryTheory CategoryTheory.Functor
open FourierMukai.CategoricalPreliminaries FourierMukai.CategoricalPreliminaries.Trans

universe v u v₁ u₁

namespace FourierMukai.Examples

/-- The double categories of adjunctions in the 2-category of categories, with left and with right
adjoints on the squares, are isomorphic ([GL26, Lemma 7.8], `lem:mates_double_cat_iso`). -/
theorem nonempty_doubleIso_lAdj_rAdj_cat :
    Nonempty (DoubleIso (lAdj Cat.{v, u}) (rAdj Cat.{v, u})) :=
  ⟨lAdjIsoRAdjCat⟩

/-- The identity functors of a category `C`, attached to every morphism of a category `S`, form an
adjoint triple in the sense of [GL26, Remark 7.23]. -/
theorem isAdjointTriple_const (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C] :
    IsAdjointTriple (S := S) (fun _ ↦ C) (fun _ ↦ 𝟭 C) (fun _ ↦ 𝟭 C) (fun _ ↦ 𝟭 C)
      (fun _ ↦ Adjunction.id) (fun _ ↦ Adjunction.id) (fun _ ↦ Iso.refl _)
      (fun _ _ ↦ (Functor.leftUnitor (𝟭 C)).symm) (fun _ ↦ Iso.refl _)
      (fun _ _ ↦ (Functor.leftUnitor (𝟭 C)).symm) (fun _ ↦ Iso.refl _)
      (fun _ _ ↦ (Functor.leftUnitor (𝟭 C)).symm) :=
  (constAdjointTriple S C).isAdjointTriple

/-- The constant pullback pseudofunctor on a category `S`: all categories are `C`, all functors the
identity of `C`. -/
def constPullPseudofunctor (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C] :
    PullPseudofunctor.{v, u, v₁, u₁} S where
  obj := (constPullPushData S C).obj
  pull := (constPullPushData S C).pull
  push := (constPullPushData S C).push
  adj := (constPullPushData S C).adj
  pullId := (constPullPushData S C).pullId
  pullComp := (constPullPushData S C).pullComp
  pull_assoc := (constPullPushData S C).pull_assoc
  pull_id_comp := (constPullPushData S C).pull_id_comp
  pull_comp_id := (constPullPushData S C).pull_comp_id

/-- The unit and counit squares of the identity 2-cell of the identity adjunction commute. -/
theorem mateUnitCounitSquares_id (C : Type u) [Category.{v} C] :
    Adjunction.MateUnitCounitSquares (G := 𝟭 C) (H := 𝟭 C) Adjunction.id Adjunction.id
      (𝟙 (𝟭 C ⋙ 𝟭 C)) :=
  Adjunction.mateUnitCounitSquares _ _ _

/-- The categories with translation have data of 2-cells that satisfy the axioms of a bicategory and
lie over those of `Cat` ([GL26, Lemma B.2], `lem:trans_is_2-cat`). -/
theorem exists_twoCellData_isBicategory :
    ∃ D : TwoCellData CatWithTranslation.toTransCat.{v, u}, D.IsBicategory ∧ D.IsOverCat :=
  CatWithTranslation.existsUnique_twoCellData.exists

end FourierMukai.Examples
