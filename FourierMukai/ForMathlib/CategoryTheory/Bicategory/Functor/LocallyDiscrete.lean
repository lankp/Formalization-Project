/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pseudofunctors out of a locally discrete bicategory are determined by their 1-dimensional data

A pseudofunctor `F` out of a locally discrete bicategory is the pseudofunctor that Mathlib's
constructors `CategoryTheory.pseudofunctorOfIsLocallyDiscrete` and
`CategoryTheory.LocallyDiscrete.mkPseudofunctor` build from the values of `F` on objects and
1-morphisms and its isomorphisms `F.mapId`, `F.mapComp`: the value of `F` on a 2-morphism, which
is an equality of 1-morphisms, is an `eqToHom`.

## Main results

* `CategoryTheory.PrelaxFunctor.map₂_eq_eqToHom`: the value of a prelax functor on a 2-morphism
  of a locally discrete bicategory.
* `CategoryTheory.Pseudofunctor.pseudofunctorOfIsLocallyDiscrete_eq`,
  `CategoryTheory.Pseudofunctor.mkPseudofunctor_eq`: the reconstruction.
-/

public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- A prelax functor sends a 2-morphism of a locally discrete bicategory, which is an equality
of 1-morphisms, to an `eqToHom`. -/
lemma PrelaxFunctor.map₂_eq_eqToHom {B : Type u₁} {C : Type u₂} [Bicategory.{w₁, v₁} B]
    [IsLocallyDiscrete B] [Bicategory.{w₂, v₂} C] (F : PrelaxFunctor B C) {a b : B}
    {f g : a ⟶ b} (φ : f ⟶ g) :
    F.map₂ φ = eqToHom (congrArg F.map (obj_ext_of_isDiscrete φ)) := by
  obtain rfl := obj_ext_of_isDiscrete φ
  obtain rfl : φ = 𝟙 f := Subsingleton.elim _ _
  exact F.map₂_id f

namespace Pseudofunctor

/-- A pseudofunctor out of a locally discrete bicategory is the pseudofunctor constructed from
its values on objects and 1-morphisms and its isomorphisms `mapId` and `mapComp`. -/
theorem pseudofunctorOfIsLocallyDiscrete_eq {B : Type u₁} {C : Type u₂} [Bicategory.{w₁, v₁} B]
    [IsLocallyDiscrete B] [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) :
    pseudofunctorOfIsLocallyDiscrete F.obj F.map F.mapId F.mapComp
      F.mapComp_assoc_eq_eqToHom F.mapComp_id_left_eq_eqToHom F.mapComp_id_right_eq_eqToHom =
      F := by
  have h {a b : B} {f g : a ⟶ b} (φ : f ⟶ g) := F.toPrelaxFunctor.map₂_eq_eqToHom φ
  obtain ⟨⟨⟨⟨obj, map⟩, map₂⟩, map₂_id, map₂_comp⟩, mapId, mapComp⟩ := F
  obtain rfl : @map₂ = fun a b f g φ ↦ eqToHom (congrArg map (obj_ext_of_isDiscrete φ)) := by
    funext a b f g φ
    exact h φ
  rfl

/-- A pseudofunctor on the locally discrete bicategory of a category is the pseudofunctor
constructed from its values on objects and morphisms and its isomorphisms `mapId` and
`mapComp`. -/
theorem mkPseudofunctor_eq {B₀ : Type u₁} {C : Type u₂} [Category.{v₁} B₀]
    [Bicategory.{w₂, v₂} C] (F : LocallyDiscrete B₀ ⥤ᵖ C) :
    LocallyDiscrete.mkPseudofunctor (fun b ↦ F.obj ⟨b⟩) (fun f ↦ F.map f.toLoc)
      (fun b ↦ F.mapId ⟨b⟩) (fun f g ↦ F.mapComp f.toLoc g.toLoc)
      (fun f g h ↦ F.mapComp_assoc_eq_eqToHom f.toLoc g.toLoc h.toLoc)
      (fun f ↦ F.mapComp_id_left_eq_eqToHom f.toLoc)
      (fun f ↦ F.mapComp_id_right_eq_eqToHom f.toLoc) = F :=
  F.pseudofunctorOfIsLocallyDiscrete_eq

end Pseudofunctor

end CategoryTheory
