/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Adjunctions whose unit has a left inverse

Let `F ⊣ G` be an adjunction whose unit has a left inverse at an object `Z`.  Then a morphism
`α : X ⟶ Z` factors through `G W` if `F α` factors through `W`.  The unit has a left inverse at `X`
as soon as some morphism `X ⟶ G Y` has one.

## Main results

* `CategoryTheory.Adjunction.isSplitMono_unit_app_of_isSplitMono`: the criterion for the unit.
* `CategoryTheory.Adjunction.exists_comp_eq_of_isSplitMono_unit_app`: the factorization.
* `CategoryTheory.Adjunction.map_map_eq_zero`: if the unit is an isomorphism, then a functor
  isomorphic to `G ⋙ K` kills `F α` if `K` kills `α`.

## Tags

adjunction, unit, split monomorphism
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory

/-- The composite of two morphisms with left inverses has a left inverse. -/
theorem IsSplitMono.comp {C : Type*} [Category* C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSplitMono f) (hg : IsSplitMono g) : IsSplitMono (f ≫ g) :=
  .mk' (hf.exists_splitMono.some.comp hg.exists_splitMono.some)

/-- Whether a natural transformation has a left inverse at an object depends only on the isomorphism
class of the object. -/
theorem NatTrans.isSplitMono_app_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (η : F ⟶ G) {X Y : C} (i : X ≅ Y) [IsSplitMono (η.app X)] : IsSplitMono (η.app Y) := by
  have h : η.app Y = F.map i.inv ≫ η.app X ≫ G.map i.hom := by
    rw [← η.naturality, ← Functor.map_comp_assoc, i.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [h]
  infer_instance

/-- The unit of an adjunction has a left inverse at `X` if a morphism `X ⟶ G Y` has one. -/
theorem Adjunction.isSplitMono_unit_app_of_isSplitMono {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D} (v : X ⟶ G.obj Y) [IsSplitMono v] :
    IsSplitMono (adj.unit.app X) :=
  .mk' ⟨G.map ((adj.homEquiv X Y).symm v) ≫ retraction v,
     (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ retraction v)
      ((adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _))).trans
        (IsSplitMono.id v))⟩

/-- If the unit of `F ⊣ G` has a left inverse at `Z`, then a morphism `α : X ⟶ Z` factors through
`G C` if `F α` factors through `C`. -/
theorem Adjunction.exists_comp_eq_of_isSplitMono_unit_app {C D : Type*}
    [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X Z : C} (α : X ⟶ Z)
    [IsSplitMono (adj.unit.app Z)] {W : D} {γ : F.obj X ⟶ W} {β : W ⟶ F.obj Z}
    (h : γ ≫ β = F.map α) : ∃ (a : X ⟶ G.obj W) (b : G.obj W ⟶ Z), a ≫ b = α :=
  ⟨adj.unit.app X ≫ G.map γ, G.map β ≫ retraction (adj.unit.app Z), by
    have h' := adj.unit.naturality α
    simp only [Functor.id_map, Functor.comp_map] at h'
    rw [Category.assoc, ← Functor.map_comp_assoc, h, ← reassoc_of% h', IsSplitMono.id,
      Category.comp_id]⟩

/-- Let `F ⊣ G` be an adjunction whose unit is an isomorphism, and `H` isomorphic to `G ⋙ K`.  If
`K` kills a morphism `α`, then `H` kills `F α`. -/
theorem Adjunction.map_map_eq_zero {C D A : Type*} [Category* C]
    [Category* D] [Category* A] [HasZeroMorphisms A] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [IsIso adj.unit] {K : C ⥤ A} {H : D ⥤ A} (φ : H ≅ G ⋙ K) {X Z : C} {α : X ⟶ Z}
    (h : K.map α = 0) : H.map (F.map α) = 0 := by
  have h₁ : G.map (F.map α) = inv (adj.unit.app X) ≫ α ≫ adj.unit.app Z :=
    (IsIso.eq_inv_comp _).2 (adj.unit.naturality α).symm
  have h₂ := φ.hom.naturality (F.map α)
  rw [Functor.comp_map, h₁, K.map_comp, K.map_comp, h, zero_comp, comp_zero, comp_zero] at h₂
  exact (cancel_mono (φ.hom.app _)).1 (h₂.trans zero_comp.symm)

end CategoryTheory
