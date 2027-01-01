/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Mates.BaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BetaPasting

/-!
# Pasting of base change morphisms: constant pullbacks and pushforwards

The base change morphisms `β` of a composite of two squares are composites of those of the squares
([GL26, Lemma 7.21 (2)]).  This applies to the constant pullbacks and pushforwards, whose base
change morphisms are all invertible.

## Main results

* `DCAG.Examples.beta_vert_comp_const`: the pasting law for the constant pullbacks and pushforwards.

## References

* [GL26] Lemma 7.21.
-/

public section

universe v u v₁ u₁

namespace DCAG.Examples

open DCAG.CategoricalPreliminaries
open CategoryTheory CategoryTheory.Functor

/-- **Non-vacuity of Lemma 7.21 (2)**: in the constant `PullPushData` every `θ` is invertible and
`𝟭 ⊣ 𝟭` is a right adjoint of every `Rf_*`, so the lemma applies to every pair of composable
commutative squares. -/
theorem beta_vert_comp_const (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]
    {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    (constPullPushData S C).beta (sl.vert_comp sr) (Adjunction.id (C := C))
        (Adjunction.id (C := C)) =
      whiskerLeft (𝟭 C) ((constPullPushData S C).pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((constPullPushData S C).beta (p := f) (q := h) (p' := f') (q' := g) sr
            (Adjunction.id (C := C)) (Adjunction.id (C := C)))
          ((constPullPushData S C).pull g') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft ((constPullPushData S C).pull h)
            ((constPullPushData S C).beta (p := f') (q := h') (p' := f'') (q' := g') sl
              (Adjunction.id (C := C)) (Adjunction.id (C := C))) ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((constPullPushData S C).pullComp h' h).inv (𝟭 C) :=
  (constPullPushData S C).beta_vert_comp sl sr Adjunction.id Adjunction.id Adjunction.id

end DCAG.Examples
