/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/TensorHomAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.InternalHomTensorCurrying
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance

/-!
# The tensor product is left adjoint to the internal Hom, for presheaves of modules

Let `F`, `G`, `H` be presheaves of modules over a presheaf of commutative rings.

## Main definitions

* `DCAG.PresheafOfModules.InternalHom.curryGlobal`: the morphism from `F` to the internal Hom of `G`
  and `H` of a morphism `F ⊗ G ⟶ H`.
* `DCAG.PresheafOfModules.InternalHom.presheafTensorHomAdjunction`: the functor `- ⊗ G` is left
  adjoint to the internal Hom out of `G`.

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open DCAG (ringPresheaf)

namespace DCAG.PresheafOfModules.InternalHom

universe v u w

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v w})
variable (F G H : _root_.PresheafOfModules.{max u v w} (ringPresheaf O))

/-- The restriction maps of the internal Hom presheaf are the re-indexing maps `homRestr`. -/
theorem internalHom_restrictₛₗ {S S' : C} (k : S' ⟶ S) (α : internalHomObj O G H S) :
    (internalHom O G H).restrictₛₗ k.op α = homRestr O G H k α := rfl

/-- Global currying: a morphism `F ⊗ G ⟶ H` becomes a morphism `F ⟶ Hom_O(G, H)`. -/
noncomputable def curryGlobal (b : F ⊗ G ⟶ H) : F ⟶ internalHom O G H :=
  _root_.PresheafOfModules.Hom.mk
    (fun X ↦ ofGlobalHom O F (internalHom O G H) X (curryGlobalMap O F G H b X.unop))
    (fun {X Y} f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      exact curryGlobalMap_restrict O F G H b f.unop x)

/-- Applying a morphism into the internal Hom presheaf, as an `O(W)`-linear map. -/
noncomputable def globalHomApplyLinear (a : F ⟶ internalHom O G H) (W : C) :
    F.obj (op W) →ₗ[O.obj (op W)] internalHomObj O G H W :=
  (a.app (op W)).hom

/-- Global uncurrying as a bilinear map, by construction. -/
noncomputable def uncurryGlobalBilin (a : F ⟶ internalHom O G H) (W : C) :
    F.obj (op W) →ₗ[O.obj (op W)] G.obj (op W) →ₗ[O.obj (op W)] H.obj (op W) :=
  (evalAtIdLinear O G H W).comp (globalHomApplyLinear O F G H a W)

/-- Global uncurrying on the tensor product of plain sections. -/
noncomputable def uncurryGlobalTensorMap (a : F ⟶ internalHom O G H) (W : C) :
    TensorProduct (O.obj (op W)) (F.obj (op W)) (G.obj (op W)) →ₗ[O.obj (op W)]
      H.obj (op W) :=
  TensorProduct.lift (uncurryGlobalBilin O F G H a W)

/-- The value of `uncurryGlobalTensorMap` on a pure tensor. -/
theorem uncurryGlobalTensorMap_tmul (a : F ⟶ internalHom O G H) (W : C)
    (x : F.obj (op W)) (y : G.obj (op W)) :
    uncurryGlobalTensorMap O F G H a W (x ⊗ₜ y) =
      sectionOfRestr O H W (𝟙 W)
        ((((a.app (op W)).hom x).app (op (Over.mk (𝟙 W)))).hom
          (restrSection O G W (𝟙 W) y)) := rfl

/-- A morphism into the internal Hom presheaf commutes with restriction, via `homRestr`. -/
private theorem hom_restrictₛₗ_internalHom (a : F ⟶ internalHom O G H) {S S' : C} (k : S' ⟶ S)
    (x : F.obj (op S)) :
    (a.app (op S')).hom (F.restrictₛₗ k.op x) = homRestr O G H k ((a.app (op S)).hom x) :=
  (naturality_restrictₛₗ O a k.op x).trans (internalHom_restrictₛₗ O G H k _)

/-- `uncurryGlobalTensorMap` is compatible with restriction. -/
theorem uncurryGlobalTensorMap_restrict (a : F ⟶ internalHom O G H) {S S' : C} (k : S' ⟶ S)
    (x : F.obj (op S)) (y : G.obj (op S)) :
    uncurryGlobalTensorMap O F G H a S'
        (F.restrictₛₗ k.op x ⊗ₜ G.restrictₛₗ k.op y) =
      H.restrictₛₗ k.op (uncurryGlobalTensorMap O F G H a S (x ⊗ₜ y)) := by
  have hα := restrMorphism_nat O G H ((a.app (op S)).hom x) (𝟙 S) k y
  rw [Category.comp_id] at hα
  have hr := homRestr_section O G H k ((a.app (op S)).hom x) (𝟙 S')
    (G.restrictₛₗ k.op y)
  rw [Category.id_comp] at hr
  rw [uncurryGlobalTensorMap_tmul, uncurryGlobalTensorMap_tmul,
    hom_restrictₛₗ_internalHom]
  exact hr.trans hα

/-- Global uncurrying, inverse to `curryGlobal`. -/
noncomputable def uncurryGlobal (a : F ⟶ internalHom O G H) : F ⊗ G ⟶ H :=
  _root_.PresheafOfModules.Hom.mk
    (fun X ↦ ofGlobalTensorHom O F G H X (uncurryGlobalTensorMap O F G H a X.unop))
    (fun {X Y} f ↦ by
      refine globalTensor_hom_ext O F G ?_
      intro x y
      exact uncurryGlobalTensorMap_restrict O F G H a f.unop x y)

/-- Global uncurrying undoes global currying. -/
theorem uncurryGlobal_curryGlobal (b : F ⊗ G ⟶ H) :
    uncurryGlobal O F G H (curryGlobal O F G H b) = b := by
  apply _root_.PresheafOfModules.hom_ext
  intro X
  refine globalTensor_hom_ext O F G ?_
  intro x y
  change uncurryGlobalTensorMap O F G H (curryGlobal O F G H b) X.unop (x ⊗ₜ y) =
    globalTensorHom O F G H b X.unop (x ⊗ₜ y)
  rw [uncurryGlobalTensorMap_tmul]
  change sectionOfRestr O H X.unop (𝟙 X.unop)
      (((curryGlobalMap O F G H b X.unop x).app (op (Over.mk (𝟙 X.unop)))).hom
        (restrSection O G X.unop (𝟙 X.unop) y)) = _
  rw [curryGlobalMap_apply, op_id, restrictₛₗ_id]

/-- Currying an uncurried morphism recovers its values on sections. -/
theorem curryGlobalMap_uncurryGlobal (a : F ⟶ internalHom O G H) (S : C) (x : F.obj (op S))
    {T : C} (q : T ⟶ S) (y : G.obj (op T)) :
    sectionOfRestr O H S q
        (((curryGlobalMap O F G H (uncurryGlobal O F G H a) S x).app
          (op (Over.mk q))).hom (restrSection O G S q y)) =
      sectionOfRestr O H S q
        ((((a.app (op S)).hom x).app (op (Over.mk q))).hom (restrSection O G S q y)) := by
  have hr := homRestr_section O G H q ((a.app (op S)).hom x) (𝟙 T) y
  rw [Category.id_comp] at hr
  rw [curryGlobalMap_apply]
  change uncurryGlobalTensorMap O F G H a T (F.restrictₛₗ q.op x ⊗ₜ y) = _
  rw [uncurryGlobalTensorMap_tmul, hom_restrictₛₗ_internalHom]
  exact hr

/-- Global currying undoes global uncurrying. -/
theorem curryGlobal_uncurryGlobal (a : F ⟶ internalHom O G H) :
    curryGlobal O F G H (uncurryGlobal O F G H a) = a := by
  refine _root_.PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    _root_.PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  exact curryGlobalMap_uncurryGlobal O F G H a X.unop x W.unop.hom y

/-- The tensor--internal-Hom correspondence on morphisms. -/
noncomputable def presheafTensorHomEquivAux : (F ⊗ G ⟶ H) ≃ (F ⟶ internalHom O G H) where
  toFun := curryGlobal O F G H
  invFun := uncurryGlobal O F G H
  left_inv := uncurryGlobal_curryGlobal O F G H
  right_inv := curryGlobal_uncurryGlobal O F G H

/-- Uncurrying is natural in the first tensor factor. -/
theorem uncurryGlobalTensorMap_comp_left
    {F' : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)}
    (f : F' ⟶ F) (a : F ⟶ internalHom O G H) (W : C) (x : F'.obj (op W))
    (y : G.obj (op W)) :
    uncurryGlobalTensorMap O F' G H (f ≫ a) W (x ⊗ₜ y) =
      uncurryGlobalTensorMap O F G H a W (f.app (op W) x ⊗ₜ y) := rfl

/-- Postcomposing a global morphism applies the postcomposed map to its values. -/
theorem globalTensorHom_comp_right (b : F ⊗ G ⟶ H)
    {H' : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)} (h : H ⟶ H') (W : C)
    (x : F.obj (op W)) (y : G.obj (op W)) :
    globalTensorHom O F G H' (b ≫ h) W (x ⊗ₜ y) =
      h.app (op W) (globalTensorHom O F G H b W (x ⊗ₜ y)) := rfl

/-- Postcomposition on internal Hom, read on plain sections. -/
theorem internalHomMapRight_section (M : _root_.PresheafOfModules.{max u v w} (ringPresheaf O))
    {N N' : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)} (hh : N ⟶ N') (U : C)
    (α : (restrFun O U).obj M ⟶ (restrFun O U).obj N) {T : C} (q : T ⟶ U)
    (w : M.obj (op T)) :
    sectionOfRestr O N' U q
        (((((internalHomMapRight O M hh).app (op U)).hom α).app (op (Over.mk q))).hom
          (restrSection O M U q w)) =
      hh.app (op T) (sectionOfRestr O N U q
        ((α.app (op (Over.mk q))).hom (restrSection O M U q w))) := rfl

section Adjunction

/-- The functor `- ⊗ G` is left adjoint to the internal Hom out of `G`. -/
@[stacks 03EO "presheaf_tensor_hom_adjunction"]
noncomputable def presheafTensorHomAdjunction :
    (tensoringRight (_root_.PresheafOfModules.{max u v w} (ringPresheaf O))).obj G ⊣
      internalHomSecondFunctor.{v, u, max u v w, u} O G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F' H' ↦ presheafTensorHomEquivAux O F' G H'
      homEquiv_naturality_left_symm := by
        intro F₁ F₂ H₁ f a
        apply _root_.PresheafOfModules.hom_ext
        intro X
        refine globalTensor_hom_ext O F₁ G ?_
        intro x y
        exact uncurryGlobalTensorMap_comp_left O F₂ G H₁ f a X.unop x y
      homEquiv_naturality_right := by
        intro F₁ H₁ H₂ b h
        refine _root_.PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        refine _root_.PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
        have hl := curryGlobalMap_apply O F₁ G H₂ (b ≫ h) X.unop x W.unop.hom y
        have hr := curryGlobalMap_apply O F₁ G H₁ b X.unop x W.unop.hom y
        have hc : globalTensorHom O F₁ G H₂ (b ≫ h) W.unop.left
              (F₁.restrictₛₗ W.unop.hom.op x ⊗ₜ y) =
            h.app (op W.unop.left) (globalTensorHom O F₁ G H₁ b W.unop.left
              (F₁.restrictₛₗ W.unop.hom.op x ⊗ₜ y)) :=
          globalTensorHom_comp_right O F₁ G H₁ b h W.unop.left _ y
        refine hl.trans (hc.trans (Eq.trans ?_ (internalHomMapRight_section O G h X.unop
            (curryGlobalMap O F₁ G H₁ b X.unop x) W.unop.hom y).symm))
        exact congrArg (h.app (op W.unop.left)) hr.symm }

end Adjunction

/-- The canonical tensor--internal-Hom equivalence on morphisms supplied by
`presheafTensorHomAdjunction`. -/
noncomputable def presheafTensorHomEquiv : (F ⊗ G ⟶ H) ≃ (F ⟶ internalHom O G H) :=
  (presheafTensorHomAdjunction O G).homEquiv F H

/-- The bijection of `presheafTensorHomAdjunction` sends `b` to the morphism that takes `x` and `y`
to `b (x ⊗ y)`. -/
@[stacks 03EO "presheaf_tensor_hom_adjunction"]
theorem presheafTensorHomEquiv_apply (b : F ⊗ G ⟶ H) (U : C) (x : F.obj (op U))
    {T : C} (q : T ⟶ U) (y : G.obj (op T)) :
    sectionOfRestr O H U q
        (((((presheafTensorHomEquiv O F G H b).app (op U)).hom x).app
          (op (Over.mk q))).hom (restrSection O G U q y)) =
      globalTensorHom O F G H b T (F.restrictₛₗ q.op x ⊗ₜ y) := by
  have h : presheafTensorHomEquiv O F G H b = curryGlobal O F G H b := rfl
  rw [h]
  exact curryGlobalMap_apply O F G H b U x q y

end DCAG.PresheafOfModules.InternalHom

end
