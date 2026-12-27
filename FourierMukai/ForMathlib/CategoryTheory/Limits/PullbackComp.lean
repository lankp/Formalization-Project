/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The pullback along a composite

For `f : X ⟶ Z`, `a : T ⟶ Z` and `g : T' ⟶ T`, the pullback of `f` along `g ≫ a` is the pullback
along `g` of the pullback of `f` along `a`.

## Main definitions

* `CategoryTheory.Limits.pullback.mapOfComp`: the morphism `X ×_Z T' ⟶ X ×_Z T` over `g`.

## Main results

* `CategoryTheory.Limits.pullback.isPullback_mapOfComp`: the square of this morphism and `g` is
  cartesian.

## Tags

pullback, cartesian square
-/

@[expose] public section

namespace CategoryTheory.Limits.pullback

variable {C : Type*} [Category* C] {X Z T T' : C} (f : X ⟶ Z) (g : T' ⟶ T) (a : T ⟶ Z)
  [HasPullback f a] [HasPullback f (g ≫ a)]

/-- The morphism `X ×_Z T' ⟶ X ×_Z T` over `g : T' ⟶ T`. -/
noncomputable def mapOfComp : pullback f (g ≫ a) ⟶ pullback f a :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by simpa using pullback.condition)

/-- The morphism `X ×_Z T' ⟶ X ×_Z T` over `g : T' ⟶ T` commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem mapOfComp_fst : mapOfComp f g a ≫ pullback.fst f a = pullback.fst f (g ≫ a) :=
  pullback.lift_fst _ _ _

/-- The morphism `X ×_Z T' ⟶ X ×_Z T` over `g : T' ⟶ T`, followed by the projection to `T`, is the
projection to `T'` followed by `g`. -/
@[reassoc (attr := simp)]
theorem mapOfComp_snd : mapOfComp f g a ≫ pullback.snd f a = pullback.snd f (g ≫ a) ≫ g :=
  pullback.lift_snd _ _ _

/-- The pullback of `f` along `g ≫ a` is the pullback along `g` of the pullback of `f` along
`a`. -/
theorem isPullback_mapOfComp :
    IsPullback (mapOfComp f g a) (pullback.snd f (g ≫ a)) (pullback.snd f a) g :=
  IsPullback.of_right (by simpa only [mapOfComp_fst] using IsPullback.of_hasPullback f (g ≫ a))
    (mapOfComp_snd f g a) (IsPullback.of_hasPullback f a)

end CategoryTheory.Limits.pullback
