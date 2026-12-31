/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# Pushforward of presheaves of modules along an equivalence

Let `F : C ⥤ D` be an equivalence of categories and `φ : S ≅ F^* R` an isomorphism of presheaves of
rings. The pushforward of presheaves of `R`-modules along `φ` is fully faithful.

## Main results

* `PresheafOfModules.pushforward_faithful`, `PresheafOfModules.pushforward_full`.
-/

@[expose] public section

open CategoryTheory Opposite

universe v v₁ v₂ u₁ u₂ u

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  [F.IsEquivalence] {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}} (φ : S ⟶ F.op ⋙ R)

/-- The pushforward along an equivalence is faithful. -/
instance pushforward_faithful : (pushforward.{v} φ).Faithful where
  map_injective h := (toPresheaf R).map_injective <|
    ((Functor.whiskeringLeft _ _ Ab).obj F.op).map_injective ((toPresheaf S).congr_map h)

/-- The pushforward along an equivalence and an isomorphism of presheaves of rings is full. -/
instance pushforward_full [IsIso φ] : (pushforward.{v} φ).Full where
  map_surjective {M N} g := by
    obtain ⟨h, hh⟩ := ((Functor.whiskeringLeft _ _ Ab).obj F.op).map_surjective
      (X := M.presheaf) (Y := N.presheaf) ((toPresheaf S).map g)
    have hg (c : C) (m : M.obj (op (F.obj c))) : h.app (op (F.obj c)) m = g.app (op c) m :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hh (op c)) m
    have hsmul (c : C) (r : R.obj (op (F.obj c))) (m : M.obj (op (F.obj c))) :
        h.app (op (F.obj c)) (r • m) = r • h.app (op (F.obj c)) m := by
      obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (φ.app (op c))).surjective r
      rw [hg, hg]
      exact (g.app (op c)).hom.map_smul (s : S.obj (op c))
        (show ((pushforward φ).obj M).obj (op c) from m)
    refine ⟨homMk h fun Z r m ↦ ?_, (toPresheaf S).map_injective hh⟩
    let e := F.objObjPreimageIso Z.unop
    refine (ConcreteCategory.bijective_of_isIso (N.presheaf.map e.hom.op)).injective ?_
    have hn (x : M.obj Z) : N.presheaf.map e.hom.op (h.app Z x) =
        h.app (op (F.obj (F.objPreimage Z.unop))) (M.map e.hom.op x) :=
      (ConcreteCategory.congr_hom (h.naturality e.hom.op) x).symm
    exact (hn _).trans <| (congrArg _ (M.map_smul e.hom.op r m)).trans <| (hsmul _ _ _).trans <|
      (congrArg _ (hn m).symm).trans (N.map_smul e.hom.op r (h.app Z m)).symm

end PresheafOfModules

end
