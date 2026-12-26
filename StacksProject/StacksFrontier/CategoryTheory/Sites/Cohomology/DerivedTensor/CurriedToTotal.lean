/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Mathlib.CategoryTheory.Whiskering

/-!
# A comparison of bifunctors through a localization, as one natural transformation

Let `Q : C ⥤ D` be a functor (the localization of complexes at the quasi-isomorphisms), let
`F : D ⥤ D ⥤ D` be a bifunctor on the target (a derived tensor product) and `G : C ⥤ C ⥤ C` one
on the source (the total tensor complex). A family of maps `τ K L : F(Q K, Q L) ⟶ Q(G(K, L))`,
natural in `K` and in `L`, is a natural transformation between the two curried bifunctors
`(K, L) ↦ F(Q K, Q L)` and `(K, L) ↦ Q(G(K, L))` on `C`. This is the form in which the canonical
map `toTensor` of a derived tensor product datum (Stacks 0FPH) is compared with the shifts:
`CategoryTheory.NatTrans.CommShift₂Int` of this transformation says that `τ` commutes with the
shifts in each variable.

## Main definitions

* `Stacks.DerivedTensor.curriedToTotal`: the natural transformation
  `Q ⋙ F ⋙ (whiskeringLeft C D D).obj Q ⟶ G ⋙ (whiskeringRight C C D).obj Q` with components `τ`.

## References

* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public section

open CategoryTheory

namespace Stacks.DerivedTensor

variable {C D : Type*} [Category C] [Category D] (Q : C ⥤ D) (F : D ⥤ D ⥤ D) (G : C ⥤ C ⥤ C)

/-- **A family `F(Q K, Q L) ⟶ Q(G(K, L))` natural in each variable, as a natural transformation
of curried bifunctors on `C`.** -/
@[simps]
def curriedToTotal (τ : ∀ K L : C, (F.obj (Q.obj K)).obj (Q.obj L) ⟶ Q.obj ((G.obj K).obj L))
    (hτ₁ : ∀ {K K' : C} (f : K ⟶ K') (L : C),
      (F.map (Q.map f)).app (Q.obj L) ≫ τ K' L = τ K L ≫ Q.map ((G.map f).app L))
    (hτ₂ : ∀ (K : C) {L L' : C} (g : L ⟶ L'),
      (F.obj (Q.obj K)).map (Q.map g) ≫ τ K L' = τ K L ≫ Q.map ((G.obj K).map g)) :
    Q ⋙ F ⋙ (Functor.whiskeringLeft C D D).obj Q ⟶ G ⋙ (Functor.whiskeringRight C C D).obj Q where
  app K :=
    { app L := τ K L
      naturality _ _ g := hτ₂ K g }
  naturality _ _ f := NatTrans.ext (funext fun L ↦ hτ₁ f L)

end Stacks.DerivedTensor
