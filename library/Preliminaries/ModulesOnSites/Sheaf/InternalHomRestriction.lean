/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Internal Hom commutes with restriction to a slice

Let `U` be an object of a ringed site and let `F` and `G` be sheaves of modules.

## Main definitions

* `DCAG.SheafOfModules.InternalHom.internalHomOverIso`: the isomorphism `Hom(F, G)|_U ≅ Hom(F|_U,
  G|_U)`.

## References

* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules.InternalHom

universe u v w m

/-- Sheaves of modules on the localized site `C/V` and on the iterated slice `(C/U)/V` agree,
along the iterated-slice equivalence `(C/U)/V ≌ C/V`. -/
noncomputable def sliceModulesEquiv (X : RingedSite.{u, v, w})
    (U : X.C) (V : Over U) :
    SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V.left) ≌
      SheafOfModules (((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).over V) := by
  let E := Over.iteratedSliceEquiv V
  let S := ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).over V
  let R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V.left
  let φ : S ⟶ (E.functor.sheafPushforwardContinuous RingCat _ _).obj R := 𝟙 _
  let ψ : R ⟶ (E.inverse.sheafPushforwardContinuous RingCat _ _).obj S := 𝟙 _
  exact _root_.SheafOfModules.pushforwardPushforwardEquivalence E φ ψ
    (by ext : 2; exact (DCAG.SheafOfModules.Tensor.ringSheaf X.O).1.map_id _)
    (by ext : 2; exact (DCAG.SheafOfModules.Tensor.ringSheaf X.O).1.map_id _)

/-- A morphism `F|_V ⟶ G|_V` on `C/V`, read as a morphism `(F|_U)|_V ⟶ (G|_U)|_V` on the
iterated slice `(C/U)/V`. -/
noncomputable def internalHomOverSection
    (X : RingedSite.{u, v, w}) (U : X.C) (V : Over U)
    (F G : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (α : internalHomObj X.O.obj F.val G.val V.left) :
    internalHomObj ((X.O.over U).obj)
      ((restrFun X.O.obj U).obj F.val)
      ((restrFun X.O.obj U).obj G.val) V := by
  let e := sliceModulesEquiv X U V
  let α₁ : F.over V.left ⟶ G.over V.left :=
    (_root_.SheafOfModules.fullyFaithfulForget _).preimage α
  exact (_root_.SheafOfModules.forget _).map (e.functor.map α₁)

/-- The comparison on sections over `V ⟶ U` is a bijection: the iterated-slice equivalence is
fully faithful, and so is the forgetful functor from sheaves of modules. -/
noncomputable def internalHomOverSectionEquiv
    (X : RingedSite.{u, v, w}) (U : X.C) (V : Over U)
    (F G : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    ((internalHomObj X.O.obj F.val G.val V.left) : Type _) ≃
      ((internalHomObj ((X.O.over U).obj)
        ((restrFun X.O.obj U).obj F.val)
        ((restrFun X.O.obj U).obj G.val) V) : Type _) := by
  let e := sliceModulesEquiv X U V
  let A := F.over V.left
  let B := G.over V.left
  let A' := (F.over U).over V
  let B' := (G.over U).over V
  let hA := _root_.SheafOfModules.fullyFaithfulForget
    ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V.left)
  let hA' := _root_.SheafOfModules.fullyFaithfulForget
    (((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).over V)
  exact (hA.homEquiv (X := A) (Y := B)).symm.trans
    ((e.fullyFaithfulFunctor.homEquiv (X := A) (Y := B)).trans
      (hA'.homEquiv (X := A') (Y := B')))

/-- The morphism of presheaves of modules `Hom(F, G)|_U ⟶ Hom(F|_U, G|_U)`. -/
noncomputable def internalHomOverIsoHom
    (X : RingedSite.{u, v, w}) (U : X.C)
    (F G : _root_.SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val) ⟶
      internalHom (X.O.over U).obj
        ((restrFun X.O.obj U).obj F.val)
        ((restrFun X.O.obj U).obj G.val) where
  app V := by
    letI : Module ((ORestr X.O.obj U).obj V)
        (((restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val)).obj V) :=
      (((restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val)).obj V).isModule
    letI : Module ((ORestr X.O.obj U).obj V) ((internalHom (X.O.over U).obj
          ((restrFun X.O.obj U).obj F.val)
          ((restrFun X.O.obj U).obj G.val)).obj V) :=
      ((internalHom (X.O.over U).obj ((restrFun X.O.obj U).obj F.val)
        ((restrFun X.O.obj U).obj G.val)).obj V).isModule
    letI : AddCommGroup
        (((restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val)).obj V) :=
      (((restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val)).obj V).isAddCommGroup
    letI : AddCommGroup ((internalHom (X.O.over U).obj
          ((restrFun X.O.obj U).obj F.val)
          ((restrFun X.O.obj U).obj G.val)).obj V) :=
      ((internalHom (X.O.over U).obj
        ((restrFun X.O.obj U).obj F.val)
        ((restrFun X.O.obj U).obj G.val)).obj V).isAddCommGroup
    exact ConcreteCategory.ofHom (C := ModuleCat ((ORestr X.O.obj U).obj V))
      { toFun := fun α => internalHomOverSection X U V.unop F G α
        map_add' := by
          intro α β; apply PresheafOfModules.hom_ext; intro W
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
        map_smul' := by
          intro r α; apply PresheafOfModules.hom_ext; intro W
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl }
  naturality := by
    intro V Z f; apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
    apply PresheafOfModules.hom_ext; intro W
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

/-- Internal Hom commutes with restriction to a slice: `Hom(F, G)|_U ≅ Hom(F|_U, G|_U)`. -/
@[stacks 0E8H]
noncomputable def internalHomOverIso
    (X : RingedSite.{u, v, w}) (U : X.C)
    (F G : _root_.SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val) ≅
      internalHom (X.O.over U).obj
        ((restrFun X.O.obj U).obj F.val)
        ((restrFun X.O.obj U).obj G.val) :=
  let app : ∀ V, (((restrFun X.O.obj U).obj
      (internalHom X.O.obj F.val G.val)).obj V) ≅
      ((internalHom (X.O.over U).obj ((restrFun X.O.obj U).obj F.val)
        ((restrFun X.O.obj U).obj G.val)).obj V) := fun V => by
    letI : IsIso ((internalHomOverIsoHom X U F G).app V) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      change Function.Bijective (internalHomOverSection X U V.unop F G)
      have he : (internalHomOverSectionEquiv X U V.unop F G).toFun =
          internalHomOverSection X U V.unop F G := by
        funext α
        let α₁ : F.over V.unop.left ⟶ G.over V.unop.left :=
          (_root_.SheafOfModules.fullyFaithfulForget _).preimage α
        change ((_root_.SheafOfModules.forget
          (((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U).over V.unop)).map
            ((sliceModulesEquiv X U V.unop).functor.map α₁)) = _
        rfl
      rw [← he]
      exact (internalHomOverSectionEquiv X U V.unop F G).bijective
    exact asIso ((internalHomOverIsoHom X U F G).app V)
  PresheafOfModules.isoMk app (by
    intro V Z f
    simpa [app] using (internalHomOverIsoHom X U F G).naturality f)

/-- Over `V ⟶ U`, the isomorphism `internalHomOverIso` restricts a morphism along the functor
`(C/U)/V ⥤ C/V`. -/
@[stacks 0E8H "canonical component on sections"]
theorem internalHomOverIso_hom_app
    (X : RingedSite.{u, v, w}) (U : X.C)
    (F G : _root_.SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (V : (Over U)ᵒᵖ)
    (α : ((restrFun X.O.obj U).obj (internalHom X.O.obj F.val G.val)).obj V)
    (W : (Over V.unop)ᵒᵖ)
    (x : ((restrFun (X.O.over U).obj V.unop).obj
      ((restrFun X.O.obj U).obj F.val)).obj W) :
    ((((internalHomOverIso X U F G).hom.app V).hom α).app W).hom x =
      (α.app ((Over.iteratedSliceForward V.unop).op.obj W)).hom x :=
  rfl

end DCAG.SheafOfModules.InternalHom

end
