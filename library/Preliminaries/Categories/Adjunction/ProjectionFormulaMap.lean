/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/ProjectionFormulaMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the map with the
counit in the second factor taken in from
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardTensorMap.lean.
-/
module

public import Preliminaries.Categories.BifunctorProdMap
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Products.Basic

/-!
# The map of the projection formula

Let `L ⊣ R` be an adjunction, `A` and `B` bifunctors on the source and the target of `L`, and
`α : A ⋙ L ⟶ L.prod L ⋙ B` a comparison. The map `A(R G, H) ⟶ R (B(G, L H))` is the adjoint
transpose of `α` followed by the counit in the first factor. With the counit in the second factor
it is a map `A(H, R G) ⟶ R (B(L H, G))`. For tensor products and a pullback–pushforward pair the
projection formula says that these are isomorphisms. -/

@[expose] public section

namespace CategoryTheory

open scoped CategoryTheory.Prod

variable {C : Type*} {D : Type*} [Category C] [Category D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- The map `A(R G, H) ⟶ R (B(G, L H))`: the adjoint transpose of the comparison followed by the
counit in the first factor. -/
public def adjunctionTensorMap (G : D) (H : C) :
    A.obj (R.obj G, H) ⟶ R.obj (B.obj (G, L.obj H)) :=
  adj.homEquiv _ _ (α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)))

/-- The transpose of `adjunctionTensorMap` is `α` at `(R G, H)` followed by `B` of the counit in the
first variable. -/
@[reassoc]
public lemma map_adjunctionTensorMap_comp_counit (G : D) (H : C) :
    L.map (adjunctionTensorMap adj A B α G H) ≫ adj.counit.app (B.obj (G, L.obj H)) =
      α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)) := by
  have h := (adj.homEquiv (A.obj (R.obj G, H)) (B.obj (G, L.obj H))).symm_apply_apply
    (α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H)))
  rw [Adjunction.homEquiv_counit] at h
  exact h

/-- The canonical map, written through the unit of the adjunction. -/
public lemma adjunctionTensorMap_eq_unit_comp (G : D) (H : C) :
    adjunctionTensorMap adj A B α G H =
      adj.unit.app (A.obj (R.obj G, H)) ≫
        R.map (α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H))) := by
  unfold adjunctionTensorMap
  exact Adjunction.homEquiv_unit adj _ _ _

/-- Transposing the canonical map after a morphism `u ×ₘ k` in the source. -/
private lemma homEquiv_symm_map_comp_adjunctionTensorMap {F : C} {G' : D} {H H' : C}
    (u : F ⟶ R.obj G') (k : H ⟶ H') :
    (adj.homEquiv _ _).symm (A.map (u ×ₘ k) ≫ adjunctionTensorMap adj A B α G' H') =
      α.app (F, H) ≫ B.map (L.map u ×ₘ L.map k) ≫ B.map (adj.counit.app G' ×ₘ 𝟙 (L.obj H')) := by
  unfold adjunctionTensorMap
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    ← Category.assoc, bifunctor_comparison_naturality A B α u k, Category.assoc]

/-- The canonical map is natural in both arguments. -/
public lemma adjunctionTensorMap_natural {G G' : D} {H H' : C} (g : G ⟶ G') (k : H ⟶ H') :
    A.map (R.map g ×ₘ k) ≫ adjunctionTensorMap adj A B α G' H' =
      adjunctionTensorMap adj A B α G H ≫ R.map (B.map (g ×ₘ L.map k)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [homEquiv_symm_map_comp_adjunctionTensorMap, Adjunction.homEquiv_naturality_right_symm,
    adjunctionTensorMap, Equiv.symm_apply_apply, Category.assoc, ← Functor.map_comp]
  rw [← B.map_comp]
  congr 2
  apply Prod.ext
  · exact adj.counit.naturality g
  · simp

/-- Tensoring the unit and then applying the canonical map is the adjoint transpose of the
comparison. -/
public lemma adjunctionTensorMap_unit (F H : C) :
    A.map (adj.unit.app F ×ₘ 𝟙 H) ≫ adjunctionTensorMap adj A B α (L.obj F) H =
      adj.homEquiv _ _ (α.app (F, H)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [homEquiv_symm_map_comp_adjunctionTensorMap, ← B.map_comp]
  simp [← CategoryTheory.prod_id]

/-- The map `A(H, R G) ⟶ R (B(L H, G))`: the adjoint transpose of the comparison followed by the
counit in the second factor. -/
public def adjunctionTensorMapSnd (H : C) (G : D) :
    A.obj (H, R.obj G) ⟶ R.obj (B.obj (L.obj H, G)) :=
  adj.homEquiv _ _ (α.app (H, R.obj G) ≫ B.map (𝟙 (L.obj H) ×ₘ adj.counit.app G))

/-- The transpose of `adjunctionTensorMapSnd` is `α` at `(H, R G)` followed by `B` of the counit in
the second variable. -/
@[reassoc]
public lemma map_adjunctionTensorMapSnd_comp_counit (H : C) (G : D) :
    L.map (adjunctionTensorMapSnd adj A B α H G) ≫ adj.counit.app (B.obj (L.obj H, G)) =
      α.app (H, R.obj G) ≫ B.map (𝟙 (L.obj H) ×ₘ adj.counit.app G) := by
  exact (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

/-- The map with the counit in the second factor is natural in both arguments. -/
public lemma adjunctionTensorMapSnd_natural {H H' : C} {G G' : D} (k : H ⟶ H') (g : G ⟶ G') :
    A.map (k ×ₘ R.map g) ≫ adjunctionTensorMapSnd adj A B α H' G' =
      adjunctionTensorMapSnd adj A B α H G ≫ R.map (B.map (L.map k ×ₘ g)) := by
  rw [adjunctionTensorMapSnd, adjunctionTensorMapSnd, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, ← Category.assoc,
    bifunctor_comparison_naturality A B α k (R.map g), Category.assoc, Category.assoc,
    ← B.map_comp, ← B.map_comp]
  congr 3
  apply Prod.ext
  · simp
  · exact adj.counit.naturality g

end CategoryTheory

end
