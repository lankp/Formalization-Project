/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/Relocalize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable

/-!
# Extension of presheaves between slices

Let `f : V ⟶ U` be a morphism of a category `C`. The extension `Λ G` to `C/U` of a presheaf `G` on
`C/V` has as sections over `a : W ⟶ U` the pairs of a morphism `ψ : W ⟶ V` with `ψ ≫ f = a` and a
section of `G` over `ψ`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizePresheafFunctor`: the functor `Λ`.
* `CategoryTheory.OverShriek.relocalizeRestrict`: the restriction of presheaves from `C/U` to `C/V`.
* `CategoryTheory.OverShriek.relocalizeAdjunction`: `Λ` is left adjoint to restriction.

## Main results

* `CategoryTheory.OverShriek.isIso_presheafToSheaf_map_presheafFunctor_map_toSheafify`: the
  coproduct presheaves of `P` and of the sheaf associated to `P` have the same associated sheaf.

## References

* [Stacks Project, Tag 03EH](https://stacks.math.columbia.edu/tag/03EH)
* [Stacks Project, Tag 04IL](https://stacks.math.columbia.edu/tag/04IL)
-/

@[expose] public section

open CategoryTheory Opposite

universe v v' u u'

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)

/-- The extension of presheaves from `C/V` to `C/U` along `f : V ⟶ U`: the sections of `Λ G` over `a
: W ⟶ U` are the pairs of a `ψ : W ⟶ V` with `ψ ≫ f = a` and a section of `G` over `ψ`. -/
def relocalizePresheafFunctor : ((Over V)ᵒᵖ ⥤ Type v) ⥤ ((Over U)ᵒᵖ ⥤ Type v) :=
  presheafFunctorToOver ⋙ Over.map (yoneda.map f) ⋙ fiberFunctor (𝟙 (yoneda.obj U))

/-- The restriction of presheaves from `C/U` to `C/V`. It is an abbreviation, so that the instances
for composition with a functor apply to it. -/
abbrev relocalizeRestrict : ((Over U)ᵒᵖ ⥤ Type v) ⥤ ((Over V)ᵒᵖ ⥤ Type v) :=
  (Functor.whiskeringLeft (Over V)ᵒᵖ (Over U)ᵒᵖ (Type v)).obj (Over.map f).op

variable {G : (Over V)ᵒᵖ ⥤ Type v} {F : (Over U)ᵒᵖ ⥤ Type v}

/-- The morphism `G ⟶ F|_{C/V}` that a morphism `Λ G ⟶ F` gives. -/
def relocalizeToRestricted (α : (relocalizePresheafFunctor f).obj G ⟶ F) :
    G ⟶ (relocalizeRestrict f).obj F where
  app W := ↾fun s ↦ α.app (op (Over.mk (W.unop.hom ≫ f))) ⟨⟨W.unop.hom, s⟩, rfl⟩
  naturality W W' g := by
    ext s
    have key : (((relocalizePresheafFunctor f).obj G).map ((Over.map f).op.map g))
        (⟨⟨W.unop.hom, s⟩, rfl⟩ :
          ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (W.unop.hom ≫ f))))
          = ⟨⟨W'.unop.hom, G.map g s⟩, rfl⟩ :=
      Subtype.ext (sigmaMk_eq G s _ g.unop rfl)
    exact (congrArg (fun t ↦ α.app (op (Over.mk (W'.unop.hom ≫ f))) t) key).symm.trans
      (NatTrans.naturality_apply α ((Over.map f).op.map g)
        (⟨⟨W.unop.hom, s⟩, rfl⟩ :
          ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (W.unop.hom ≫ f)))))

/-- Let `β : G ⟶ F|_{C/V}` be a morphism, `ψ ≫ f = W.hom` and `s` a section of `G` over `ψ`. This is
the section `β(s)` of `F` over `W`. -/
def relocalizeDescend (β : G ⟶ (relocalizeRestrict f).obj F) {W : Over U} {ψ : W.left ⟶ V}
    (h : ψ ≫ f = W.hom) (s : G.obj (op (Over.mk ψ))) : F.obj (op W) :=
  F.map (Over.homMk (𝟙 W.left) (by rw [Category.id_comp]; exact h) :
      W ⟶ Over.mk (ψ ≫ f)).op (β.app (op (Over.mk ψ)) s)

/-- The section `β(s)` of `F` over `W` is compatible with restriction. -/
lemma relocalizeDescend_map (β : G ⟶ (relocalizeRestrict f).obj F) {W W' : Over U} (m : W' ⟶ W)
    {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) (s : G.obj (op (Over.mk ψ))) :
    F.map m.op (relocalizeDescend f β h s) =
      relocalizeDescend f β (W := W') (ψ := m.left ≫ ψ)
        (by rw [Category.assoc, h]; exact Over.w m)
        (G.map (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ).op s) := by
  have hβ : β.app (op (Over.mk (m.left ≫ ψ)))
        (G.map (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ).op s)
      = F.map ((Over.map f).map
          (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ)).op
        (β.app (op (Over.mk ψ)) s) :=
    NatTrans.naturality_apply β
      (Over.homMk m.left rfl : Over.mk (m.left ≫ ψ) ⟶ Over.mk ψ).op s
  unfold relocalizeDescend
  rw [hβ, ← F.map_comp_apply, ← F.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun n : W' ⟶ Over.mk (ψ ≫ f) ↦ F.map n.op (β.app (op (Over.mk ψ)) s))
    (Over.OverMorphism.ext (by simp))

/-- The morphism `Λ G ⟶ F` that a morphism `G ⟶ F|_{C/V}` gives. -/
def relocalizeOfRestricted (β : G ⟶ (relocalizeRestrict f).obj F) :
    (relocalizePresheafFunctor f).obj G ⟶ F where
  app W := ↾fun p ↦ relocalizeDescend f β (W := W.unop) (ψ := p.val.fst) p.2 p.val.snd
  naturality W W' g := by
    ext ⟨⟨ψ, s⟩, hψ⟩
    exact (relocalizeDescend_map f β g.unop (ψ := ψ) hψ s).symm

/-- For `W = (ψ ≫ f)` the section `relocalizeDescend f β _ s` is `β(s)`. -/
lemma relocalizeDescend_self (β : G ⟶ (relocalizeRestrict f).obj F) {X : C} (ψ : X ⟶ V)
    (s : G.obj (op (Over.mk ψ))) :
    relocalizeDescend f β (W := Over.mk (ψ ≫ f)) (ψ := ψ) rfl s = β.app (op (Over.mk ψ)) s := by
  unfold relocalizeDescend
  have hid : (Over.homMk (𝟙 (Over.mk (ψ ≫ f)).left)
      (by rw [Category.id_comp]) : Over.mk (ψ ≫ f) ⟶ Over.mk (ψ ≫ f)) = 𝟙 _ :=
    Over.OverMorphism.ext (by simp)
  rw [hid]
  simp

/-- The morphism `G ⟶ F|_{C/V}` of the morphism `Λ G ⟶ F` of `β` is `β`. -/
lemma relocalizeToRestricted_relocalizeOfRestricted (β : G ⟶ (relocalizeRestrict f).obj F) :
    relocalizeToRestricted f (relocalizeOfRestricted f β) = β := by
  ext W s
  exact relocalizeDescend_self f β W.unop.hom s

/-- The morphism `Λ G ⟶ F` of the morphism `G ⟶ F|_{C/V}` of `α` is `α`. -/
lemma relocalizeOfRestricted_relocalizeToRestricted
    (α : (relocalizePresheafFunctor f).obj G ⟶ F) :
    relocalizeOfRestricted f (relocalizeToRestricted f α) = α := by
  ext W ⟨⟨ψ, s⟩, hψ⟩
  have key : ((((relocalizePresheafFunctor f).obj G).map
        (Over.homMk (𝟙 W.unop.left) (by rw [Category.id_comp]; exact hψ) :
          W.unop ⟶ Over.mk (ψ ≫ f)).op)
      (⟨⟨ψ, s⟩, rfl⟩ :
        ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (ψ ≫ f))))) = ⟨⟨ψ, s⟩, hψ⟩ :=
    Subtype.ext (sigmaMk_eq_self G s _ (by simp))
  exact ((NatTrans.naturality_apply α
    (Over.homMk (𝟙 W.unop.left) (by rw [Category.id_comp]; exact hψ) :
      W.unop ⟶ Over.mk (ψ ≫ f)).op
    (⟨⟨ψ, s⟩, rfl⟩ :
      ((relocalizePresheafFunctor f).obj G).obj (op (Over.mk (ψ ≫ f))))).symm.trans
      (congrArg (fun t ↦ α.app W t) key))

/-- The extension of presheaves along `f : V ⟶ U` is left adjoint to restriction from `C/U` to
`C/V`. -/
def relocalizeAdjunction : relocalizePresheafFunctor f ⊣ relocalizeRestrict f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := relocalizeToRestricted f
          invFun := relocalizeOfRestricted f
          left_inv := relocalizeOfRestricted_relocalizeToRestricted f
          right_inv := relocalizeToRestricted_relocalizeOfRestricted f }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

noncomputable section

variable (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)]

variable [HasWeakSheafify (J.over U) (Type v)]
  [((Over.forget U).sheafPushforwardContinuous (Type v) (J.over U) J).IsRightAdjoint]

/-- The morphism `P ⟶ P^#` of presheaves on `C/U` induces an isomorphism of the sheaves associated
to the coproduct presheaves. -/
instance isIso_presheafToSheaf_map_presheafFunctor_map_toSheafify
    (P : (Over U)ᵒᵖ ⥤ Type v) :
    IsIso ((presheafToSheaf J (Type v)).map
      ((presheafFunctor (U := U)).map (toSheafify (J.over U) P))) := by
  have key : (sheafifyNatIso (U := U) J).hom.app P ≫
      (presheafToSheaf J (Type v)).map ((presheafFunctor (U := U)).map (toSheafify (J.over U) P)) =
      ((Over.forget U).sheafPullback (Type v) (J.over U) J).map
          ((presheafToSheaf (J.over U) (Type v)).map (toSheafify (J.over U) P)) ≫
        (sheafifyNatIso (U := U) J).hom.app (sheafify (J.over U) P) :=
    ((sheafifyNatIso (U := U) J).hom.naturality (toSheafify (J.over U) P)).symm
  have : IsIso ((sheafifyNatIso (U := U) J).hom.app P ≫
      (presheafToSheaf J (Type v)).map
        ((presheafFunctor (U := U)).map (toSheafify (J.over U) P))) := by
    rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left ((sheafifyNatIso (U := U) J).hom.app P) _

end

end CategoryTheory.OverShriek
