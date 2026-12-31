/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PushforwardIndexIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Preliminaries.ModulesOnSites.Presheaf.Tensor

/-!
# Pushforward of presheaves of modules along isomorphic functors

Let `K` and `L` be functors `C ⥤ D`, with morphisms of presheaves of rings `φ : S ⟶ K.op ⋙ R` and `ψ
: S ⟶ L.op ⋙ R`.

## Main definitions

* `DCAG.PresheafOfModules.pushforwardIndexMap`: the morphism between the pushforwards of a natural
  transformation that is compatible with `φ` and `ψ`.
* `DCAG.PresheafOfModules.pushforwardIsoOfIndexIso`: the isomorphism between the pushforwards of an
  isomorphism `K ≅ L` that is compatible with `φ` and `ψ`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe w t v₁ u₁ v₂ u₂

namespace DCAG.PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {R : Dᵒᵖ ⥤ RingCat.{t}} {S : Cᵒᵖ ⥤ RingCat.{t}}

section

variable {K L : C ⥤ D} {φ : S ⟶ K.op ⋙ R} {ψ : S ⟶ L.op ⋙ R}

/-- The compatibility of `β` with `φ` and `ψ`, as an equality of ring homomorphisms at an object. -/
theorem app_hom_eq_comp (β : K.op ⟶ L.op) (h : φ ≫ Functor.whiskerRight β R = ψ) (X : Cᵒᵖ) :
    (ψ.app X).hom = ((R.map (β.app X)).hom).comp (φ.app X).hom := by
  have h0 : φ.app X ≫ R.map (β.app X) = ψ.app X := NatTrans.congr_app h X
  exact congrArg _ (h0 ..).symm

/-- The component at an object `X` of the comparison of the two pushforwards of `M`: the
restriction map `M.map (β.app X)`, made `S.obj X`-linear by `app_hom_eq_comp`. -/
def pushforwardIndexApp (β : K.op ⟶ L.op) (h : φ ≫ Functor.whiskerRight β R = ψ)
    (M : PresheafOfModules.{w} R) (X : Cᵒᵖ) :
    ((PresheafOfModules.pushforward.{w} φ).obj M).obj X ⟶
      ((PresheafOfModules.pushforward.{w} ψ).obj M).obj X :=
  (ModuleCat.restrictScalars (φ.app X).hom).map (M.map (β.app X)) ≫
    (ModuleCat.restrictScalarsComp'App (φ.app X).hom (R.map (β.app X)).hom (ψ.app X).hom
      (app_hom_eq_comp β h X) (M.obj (L.op.obj X))).inv

/-- The comparison of the two pushforwards of `M` is the restriction map of `M` along `β`. -/
@[simp] theorem pushforwardIndexApp_apply (β : K.op ⟶ L.op)
    (h : φ ≫ Functor.whiskerRight β R = ψ) (M : PresheafOfModules.{w} R) (X : Cᵒᵖ)
    (x : ((PresheafOfModules.pushforward.{w} φ).obj M).obj X) :
    pushforwardIndexApp β h M X x = M.map (β.app X) x := rfl

/-- The comparison of the two pushforwards of a fixed presheaf of modules `M`, as a morphism of
presheaves of modules over `S`. -/
def pushforwardIndexObjMap (β : K.op ⟶ L.op) (h : φ ≫ Functor.whiskerRight β R = ψ)
    (M : PresheafOfModules.{w} R) :
    (PresheafOfModules.pushforward.{w} φ).obj M ⟶
      (PresheafOfModules.pushforward.{w} ψ).obj M where
  app X := pushforwardIndexApp β h M X
  naturality {X Y} f := by
    have key : ∀ y : M.obj (K.op.obj X),
        M.map (β.app Y) (M.map (K.op.map f) y) = M.map (L.op.map f) (M.map (β.app X) y) := by
      intro y
      rw [← M.map_comp_apply, ← M.map_comp_apply, β.naturality f]
    refine ModuleCat.hom_ext (@LinearMap.ext _ _ _ _ _ _ _ _ (_) (_) _ _ _ fun x => ?_)
    exact key x

/-- The comparison of the pushforward along `K` with the pushforward along `L`, induced by a
natural transformation `β : K.op ⟶ L.op` compatible with the two scalar morphisms. -/
def pushforwardIndexMap (β : K.op ⟶ L.op) (h : φ ≫ Functor.whiskerRight β R = ψ) :
    PresheafOfModules.pushforward.{w} φ ⟶ PresheafOfModules.pushforward.{w} ψ where
  app M := pushforwardIndexObjMap β h M
  naturality {M N} g := by
    refine PresheafOfModules.hom_ext fun X => ?_
    refine ModuleCat.hom_ext (@LinearMap.ext _ _ _ _ _ _ _ _ (_) (_) _ _ _ fun x => ?_)
    exact (PresheafOfModules.naturality_apply g (β.app X) x).symm

/-- Every component of `pushforwardIndexMap` is a restriction map of the presheaf of modules
being pushed forward: no part of the module structure is discarded. -/
@[simp] theorem pushforwardIndexMap_app_app_apply (β : K.op ⟶ L.op)
    (h : φ ≫ Functor.whiskerRight β R = ψ) (M : PresheafOfModules.{w} R) (X : Cᵒᵖ)
    (x : ((PresheafOfModules.pushforward.{w} φ).obj M).obj X) :
    ((pushforwardIndexMap.{w} β h).app M).app X x = M.map (β.app X) x := rfl

end

section

variable {K L : C ⥤ D} (α : K ≅ L) {φ : S ⟶ K.op ⋙ R} {ψ : S ⟶ L.op ⋙ R}

/-- If an isomorphism is compatible with `φ` and `ψ`, then its inverse is compatible with `ψ` and
`φ`. -/
theorem whiskerRight_hom_comp (h : φ ≫ Functor.whiskerRight (NatIso.op α).inv R = ψ) :
    ψ ≫ Functor.whiskerRight (NatIso.op α).hom R = φ := by
  rw [← h, Category.assoc, ← Functor.whiskerRight_comp, Iso.inv_hom_id,
    Functor.whiskerRight_id', Category.comp_id]

/-- If `K = L` and `φ`, `ψ` are the same morphism, then the isomorphism of the equality is
compatible with them. -/
theorem comp_whiskerRight_eqToIso_inv (e : K = L) (h : HEq φ ψ) :
    φ ≫ Functor.whiskerRight (NatIso.op (eqToIso e)).inv R = ψ := by
  subst e
  obtain rfl := eq_of_heq h
  simp

/-- The isomorphism between the pushforwards along `K` and `L` of an isomorphism `K ≅ L` that is
compatible with `φ` and `ψ`. -/
def pushforwardIsoOfIndexIso (h : φ ≫ Functor.whiskerRight (NatIso.op α).inv R = ψ) :
    PresheafOfModules.pushforward.{w} φ ≅ PresheafOfModules.pushforward.{w} ψ where
  hom := pushforwardIndexMap.{w} (NatIso.op α).inv h
  inv := pushforwardIndexMap.{w} (NatIso.op α).hom (whiskerRight_hom_comp α h)
  hom_inv_id := by
    refine NatTrans.ext (funext fun M => PresheafOfModules.hom_ext fun X => ?_)
    refine ModuleCat.hom_ext (@LinearMap.ext _ _ _ _ _ _ _ _ (_) (_) _ _ _ fun x => ?_)
    have key : ∀ y : M.obj (K.op.obj X),
        M.map ((NatIso.op α).hom.app X) (M.map ((NatIso.op α).inv.app X) y) = y := by
      intro y
      rw [← M.map_comp_apply, (NatIso.op α).inv_hom_id_app, _root_.PresheafOfModules.map_id_apply]
    exact key x
  inv_hom_id := by
    refine NatTrans.ext (funext fun M => PresheafOfModules.hom_ext fun X => ?_)
    refine ModuleCat.hom_ext (@LinearMap.ext _ _ _ _ _ _ _ _ (_) (_) _ _ _ fun x => ?_)
    have key : ∀ y : M.obj (L.op.obj X),
        M.map ((NatIso.op α).inv.app X) (M.map ((NatIso.op α).hom.app X) y) = y := by
      intro y
      rw [← M.map_comp_apply, (NatIso.op α).hom_inv_id_app, _root_.PresheafOfModules.map_id_apply]
    exact key x

/-- The forward direction of `pushforwardIsoOfIndexIso` is the restriction map of the presheaf
of modules along `(NatIso.op α).inv`. -/
@[simp] theorem pushforwardIsoOfIndexIso_hom_app_app_apply
    (h : φ ≫ Functor.whiskerRight (NatIso.op α).inv R = ψ)
    (M : PresheafOfModules.{w} R) (X : Cᵒᵖ)
    (x : ((PresheafOfModules.pushforward.{w} φ).obj M).obj X) :
    (((pushforwardIsoOfIndexIso.{w} α h).hom.app M).app X) x =
      M.map ((NatIso.op α).inv.app X) x := rfl

/-- The backward direction of `pushforwardIsoOfIndexIso` is the restriction map of the presheaf
of modules along `(NatIso.op α).hom`. -/
@[simp] theorem pushforwardIsoOfIndexIso_inv_app_app_apply
    (h : φ ≫ Functor.whiskerRight (NatIso.op α).inv R = ψ)
    (M : PresheafOfModules.{w} R) (X : Cᵒᵖ)
    (x : ((PresheafOfModules.pushforward.{w} ψ).obj M).obj X) :
    (((pushforwardIsoOfIndexIso.{w} α h).inv.app M).app X) x =
      M.map ((NatIso.op α).hom.app X) x := rfl

end

end DCAG.PresheafOfModules

end
