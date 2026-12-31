/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoextendScalarsRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsCoextension

/-!
# Coextension of scalars commutes with restriction to an object

## References

* [Stacks Project, Tag 0932](https://stacks.math.columbia.edu/tag/0932)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite DCAG.PresheafOfModules.CoextendScalars

namespace DCAG.SheafOfModules.CoextendScalars

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {O O' : Sheaf J RingCat.{u}}

/-- The restriction to `U` of a morphism of sheaves of rings. -/
abbrev sliceHom (φ : O ⟶ O') (U : C) : O.over U ⟶ O'.over U :=
  (J.overPullback RingCat.{u} U).map φ

/-- The modules on `C/V` and on `(C/U)/V` are equivalent. -/
def sliceModulesEquiv (O : Sheaf J RingCat.{u}) (U : C) (V : Over U) :
    _root_.SheafOfModules.{u} (O.over V.left) ≌
      _root_.SheafOfModules.{u} ((O.over U).over V) := by
  let E := Over.iteratedSliceEquiv V
  let S := (O.over U).over V
  let R := O.over V.left
  let φ : S ⟶ (E.functor.sheafPushforwardContinuous RingCat _ _).obj R := 𝟙 _
  let ψ : R ⟶ (E.inverse.sheafPushforwardContinuous RingCat _ _).obj S := 𝟙 _
  exact _root_.SheafOfModules.pushforwardPushforwardEquivalence E φ ψ
    (by ext : 2; exact O.1.map_id _)
    (by ext : 2; exact O.1.map_id _)

/-- The sheaf of rings `O'` as an `O`-module. -/
abbrev unitAsModule (φ : O ⟶ O') : _root_.SheafOfModules.{u} O :=
  (_root_.SheafOfModules.restrictScalars φ).obj (.unit O')

/-- A section over `V` of the coextension of scalars of `B`, as one of that of `B|_U`. -/
def coextOverSection (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) (V : Over U)
    (α : coextSec φ.hom B.val (op V.left)) :
    coextSec (sliceHom φ U).hom (B.over U).val (op V) := by
  let e := sliceModulesEquiv O U V
  let α₁ : (unitAsModule φ).over V.left ⟶ B.over V.left :=
    (_root_.SheafOfModules.fullyFaithfulForget _).preimage α
  exact (_root_.SheafOfModules.forget _).map (e.functor.map α₁)

/-- The sections over `V` of the coextension of scalars of `B` are those of that of `B|_U`. -/
def coextOverSectionEquiv (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) (V : Over U) :
    coextSec φ.hom B.val (op V.left) ≃ coextSec (sliceHom φ U).hom (B.over U).val (op V) := by
  let e := sliceModulesEquiv O U V
  let A := (unitAsModule φ).over V.left
  let Bo := B.over V.left
  let hA := _root_.SheafOfModules.fullyFaithfulForget (O.over V.left)
  let hA' := _root_.SheafOfModules.fullyFaithfulForget ((O.over U).over V)
  exact (hA.homEquiv (X := A) (Y := Bo)).symm.trans
    ((e.fullyFaithfulFunctor.homEquiv (X := A) (Y := Bo)).trans
      (hA'.homEquiv (X := e.functor.obj A) (Y := e.functor.obj Bo)))

/-- `coextOverSectionEquiv` is `coextOverSection`. -/
theorem coextOverSectionEquiv_toFun (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O)
    (V : Over U) :
    (coextOverSectionEquiv φ U B V).toFun = coextOverSection φ U B V := by
  rfl

/-- The value of `coextOverSection φ U B V α` is that of `α`. -/
theorem coextOverSection_app (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O)
    (V : Over U) (α : coextSec φ.hom B.val (op V.left)) (W : (Over V)ᵒᵖ)
    (x : (restrictToOver V (O'asOModule (sliceHom φ U).hom)).obj W) :
    ((coextOverSection φ U B V α).app W).hom x =
      (α.app ((Over.iteratedSliceForward V).op.obj W)).hom x :=
  rfl

/-- The morphism from the restriction to `U` of the coextension of scalars to the coextension of
scalars of the restriction. -/
def coextOverHom (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) :
    ((coextendScalars φ).obj B).over U ⟶
      (coextendScalars (sliceHom φ U)).obj (B.over U) :=
  coextendScalarsSheafHomEquiv (sliceHom φ U) (((coextendScalars φ).obj B).over U) (B.over U)
    ((_root_.SheafOfModules.overFunctor O U).map
      ((restrictScalarsCoextendScalarsAdjunction φ).counit.app B))

/-- The value of `coextOverHom` on a section. -/
theorem coextOverHom_app_apply (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O)
    (V : (Over U)ᵒᵖ) (α : coextSec φ.hom B.val (op V.unop.left)) (W : (Over V.unop)ᵒᵖ)
    (a' : (O'.obj.obj (op W.unop.left.left) : Type u)) :
    ((((coextOverHom φ U B).val.app V).hom α).app W).hom a' =
      (α.app (op (Over.mk W.unop.hom.left))).hom a' :=
  (invSecVal_smul φ.hom B.val (op W.unop.left.left) a'
      (coextRestrFun φ.hom B.val (W.unop.hom.left).op α)).trans
    (coextRestrFun_app_apply φ.hom B.val (W.unop.hom.left).op α
      (𝟙 W.unop.left.left) W.unop.hom.left (Category.id_comp _) a')

/-- `coextOverHom` is `coextOverSection` on sections. -/
theorem coextOverHom_val_app (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O)
    (V : (Over U)ᵒᵖ) (α : coextSec φ.hom B.val (op V.unop.left)) :
    ((coextOverHom φ U B).val.app V).hom α = coextOverSection φ U B V.unop α := by
  refine PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun a' ↦ ?_)
  exact (coextOverHom_app_apply φ U B V α W a').trans
    (coextOverSection_app φ U B V.unop α W a').symm

/-- `coextOverHom` is an isomorphism on sections. -/
instance isIso_coextOverHom_val_app (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O)
    (V : (Over U)ᵒᵖ) : IsIso ((coextOverHom φ U B).val.app V) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : (fun α ↦ ((coextOverHom φ U B).val.app V).hom α) =
      (coextOverSectionEquiv φ U B V.unop).toFun := by
    rw [coextOverSectionEquiv_toFun]
    funext α
    exact coextOverHom_val_app φ U B V α
  rw [show ⇑((coextOverHom φ U B).val.app V) = (coextOverSectionEquiv φ U B V.unop).toFun from he]
  exact (coextOverSectionEquiv φ U B V.unop).bijective

/-- `coextOverHom` is an isomorphism of presheaves. -/
instance isIso_coextOverHom_val (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) :
    IsIso (coextOverHom φ U B).val :=
  (PresheafOfModules.isoMk (fun V ↦ asIso ((coextOverHom φ U B).val.app V))
    (fun _ _ f ↦ (coextOverHom φ U B).val.naturality f)).isIso_hom

/-- `coextOverHom` is an isomorphism. -/
instance isIso_coextOverHom (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) :
    IsIso (coextOverHom φ U B) := by
  have h : IsIso ((_root_.SheafOfModules.forget (O'.over U)).map (coextOverHom φ U B)) :=
    inferInstanceAs (IsIso (coextOverHom φ U B).val)
  exact isIso_of_reflects_iso (coextOverHom φ U B) (_root_.SheafOfModules.forget (O'.over U))

/-- Coextension of scalars commutes with restriction to `U`. -/
def sheafCoextOverIso (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) :
    ((coextendScalars φ).obj B).over U ≅
      (coextendScalars (sliceHom φ U)).obj (B.over U) :=
  asIso (coextOverHom φ U B)

/-- The bijection of the adjunction is `coextendScalarsSheafHomEquiv`. -/
theorem adj_homEquiv_apply (φ : O ⟶ O') (G : _root_.SheafOfModules.{u} O')
    (F : _root_.SheafOfModules.{u} O)
    (g : (_root_.SheafOfModules.restrictScalars φ).obj G ⟶ F) :
    (restrictScalarsCoextendScalarsAdjunction φ).homEquiv G F g =
      coextendScalarsSheafHomEquiv φ G F g := by
  simp only [restrictScalarsCoextendScalarsAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The adjoint of `coextOverHom` is the restriction of the counit. -/
theorem homEquiv_symm_coextOverHom (φ : O ⟶ O') (U : C) (B : _root_.SheafOfModules.{u} O) :
    ((restrictScalarsCoextendScalarsAdjunction (sliceHom φ U)).homEquiv
        (((coextendScalars φ).obj B).over U) (B.over U)).symm (coextOverHom φ U B) =
      (_root_.SheafOfModules.overFunctor O U).map
        ((restrictScalarsCoextendScalarsAdjunction φ).counit.app B) :=
  (congrArg (((restrictScalarsCoextendScalarsAdjunction (sliceHom φ U)).homEquiv
      (((coextendScalars φ).obj B).over U) (B.over U)).symm)
    (adj_homEquiv_apply (sliceHom φ U) (((coextendScalars φ).obj B).over U) (B.over U)
      ((_root_.SheafOfModules.overFunctor O U).map
        ((restrictScalarsCoextendScalarsAdjunction φ).counit.app B))).symm).trans
    (Equiv.symm_apply_apply _ _)

/-- `coextOverHom` is natural in `B`. -/
theorem coextOverHom_naturality (φ : O ⟶ O') (U : C) {B B' : _root_.SheafOfModules.{u} O}
    (f : B ⟶ B') :
    (_root_.SheafOfModules.overFunctor O' U).map ((coextendScalars φ).map f) ≫
        coextOverHom φ U B' =
      coextOverHom φ U B ≫ (coextendScalars (sliceHom φ U)).map
        ((_root_.SheafOfModules.overFunctor O U).map f) := by
  refine ((restrictScalarsCoextendScalarsAdjunction (sliceHom φ U)).homEquiv
    (((coextendScalars φ).obj B).over U) (B'.over U)).symm.injective ?_
  rw [Adjunction.homEquiv_naturality_left_symm
      (restrictScalarsCoextendScalarsAdjunction (sliceHom φ U))
      ((_root_.SheafOfModules.overFunctor O' U).map ((coextendScalars φ).map f))
      (coextOverHom φ U B'),
    Adjunction.homEquiv_naturality_right_symm
      (restrictScalarsCoextendScalarsAdjunction (sliceHom φ U))
      (coextOverHom φ U B) ((_root_.SheafOfModules.overFunctor O U).map f),
    homEquiv_symm_coextOverHom, homEquiv_symm_coextOverHom]
  exact ((_root_.SheafOfModules.overFunctor O U).map_comp
      ((_root_.SheafOfModules.restrictScalars φ).map ((coextendScalars φ).map f))
      ((restrictScalarsCoextendScalarsAdjunction φ).counit.app B')).symm.trans
    ((congrArg (_root_.SheafOfModules.overFunctor O U).map
        ((restrictScalarsCoextendScalarsAdjunction φ).counit.naturality f)).trans
      ((_root_.SheafOfModules.overFunctor O U).map_comp
        ((restrictScalarsCoextendScalarsAdjunction φ).counit.app B) f))

end DCAG.SheafOfModules.CoextendScalars
