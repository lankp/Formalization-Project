/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flat presheaves and sheaves of modules

A presheaf or sheaf of modules is flat if the tensor product with it is exact.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorRight`: the tensor product with a
  presheaf of modules, for independent universes.
* `AlgebraicGeometry.SheafOfModules.PresheafOfModules.IsFlat`,
  `AlgebraicGeometry.SheafOfModules.IsFlat`: flat presheaves and sheaves of modules.
* `AlgebraicGeometry.SheafOfModules.IsFlatMap`: flat morphisms of sheaves of rings.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TensorProduct

universe v u w z z₁

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C]

namespace PresheafOfModules

/-- The restriction map of the objectwise tensor product of two presheaves of modules. -/
noncomputable def tensorMap {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (G : _root_.PresheafOfModules.{z₁} (ringPresheaf O))
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ModuleCat.of ((ringPresheaf O).obj X)
        (G.obj X ⊗[(ringPresheaf O).obj X] F.obj X) ⟶
      (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).obj
        (ModuleCat.of ((ringPresheaf O).obj Y)
          (G.obj Y ⊗[(ringPresheaf O).obj Y] F.obj Y)) := by
  let T := (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).obj
    (ModuleCat.of ((ringPresheaf O).obj Y)
      (G.obj Y ⊗[(ringPresheaf O).obj Y] F.obj Y))
  letI : Module ((ringPresheaf O).obj X) T := T.isModule
  let l : (G.obj X ⊗[(ringPresheaf O).obj X] F.obj X) →ₗ[(ringPresheaf O).obj X] T := {
    toFun := TensorProduct.map (G.restrictₛₗ f) (F.restrictₛₗ f)
    map_add' := map_add _
    map_smul' := fun r x ↦
      (TensorProduct.map (G.restrictₛₗ f) (F.restrictₛₗ f)).map_smulₛₗ r x }
  exact ConcreteCategory.ofHom l

/-- The restriction map of the objectwise tensor product sends `x ⊗ y` to the tensor product of the
restrictions. -/
@[simp]
lemma tensorMap_tmul {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (G : _root_.PresheafOfModules.{z₁} (ringPresheaf O))
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : G.obj X) (y : F.obj X) :
    tensorMap G F f (x ⊗ₜ[(ringPresheaf O).obj X] y) =
      G.map f x ⊗ₜ[(ringPresheaf O).obj Y] F.map f y := rfl

/-- The objectwise tensor product of two presheaves of modules, for independent universes. -/
@[sga "4 IV 12.10" "special case"]
noncomputable def tensorObj {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (G : _root_.PresheafOfModules.{z₁} (ringPresheaf O))
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O)) :
    _root_.PresheafOfModules.{max z₁ z} (ringPresheaf O) where
  obj X := ModuleCat.of ((ringPresheaf O).obj X)
    (G.obj X ⊗[(ringPresheaf O).obj X] F.obj X)
  map f := tensorMap G F f
  map_id X := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    exact (tensorMap_tmul ..).trans (congrArg₂
      (fun (a : G.obj X) (b : F.obj X) ↦ a ⊗ₜ[(ringPresheaf O).obj X] b)
      (ConcreteCategory.congr_hom (G.map_id X) x)
      (ConcreteCategory.congr_hom (F.map_id X) y))
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    change tensorMap G F (f ≫ g) (x ⊗ₜ[(ringPresheaf O).obj _] y) = _
    rw [tensorMap_tmul, G.map_comp_apply]
    exact congrArg _ (F.map_comp_apply ..)

/-- The tensor product with `F` on the right, as a functor on presheaves of modules, for independent
universes. -/
@[implicit_reducible]
noncomputable def tensorRight {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O)) :
    _root_.PresheafOfModules.{z₁} (ringPresheaf O) ⥤
      _root_.PresheafOfModules.{max z₁ z} (ringPresheaf O) where
  obj G := tensorObj G F
  map {G H} φ := {
    app := fun X ↦ ModuleCat.ofHom (TensorProduct.map (φ.app X).hom LinearMap.id)
    naturality := by
      intro X Y f
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      ext x y
      change ((tensorMap G F f ≫ (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).map
          (ModuleCat.ofHom (TensorProduct.map (φ.app Y).hom LinearMap.id)))
            (x ⊗ₜ[(ringPresheaf O).obj X] y)) =
        ((ModuleCat.ofHom (TensorProduct.map (φ.app X).hom LinearMap.id) ≫
          tensorMap H F f) (x ⊗ₜ[(ringPresheaf O).obj X] y))
      change φ.app Y (G.map f x) ⊗ₜ[(ringPresheaf O).obj Y] F.map f y =
        H.map f (φ.app X x) ⊗ₜ[(ringPresheaf O).obj Y] F.map f y
      exact congrArg₂ (fun a b ↦ a ⊗ₜ[(ringPresheaf O).obj Y] b)
        (_root_.PresheafOfModules.naturality_apply φ f x) rfl }
  map_id G := by
    refine _root_.PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext ?_)
    ext x y
    rfl
  map_comp φ ψ := by
    refine _root_.PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext ?_)
    ext x y
    rfl

/-- A presheaf of modules `F` is flat if the functor `- ⊗ F` is exact. -/
@[stacks 03ER "part (1)"]
abbrev IsFlat {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O)) : Prop :=
  exactFunctor (_root_.PresheafOfModules.{z} (ringPresheaf O)) _ (tensorRight F)

end PresheafOfModules

variable {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A sheaf of modules `F` is flat if the functor `- ⊗ F` on sheaves of modules is exact. -/
@[stacks 05ND, stacks 03ER "part (3)", stacks 08M5 "the pullback ring",
  sga "4 V 1.1" "commutative case"]
abbrev IsFlat {O : Sheaf J CommRingCat.{w}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [HasWeakSheafify J AddCommGrpCat.{z}]
    (F : _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) : Prop :=
  exactFunctor _ _ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj F)

/-- A morphism of sheaves of rings is flat if its target is flat as a module over its source. -/
@[stacks 03ER "part (4)"]
abbrev IsFlatMap {O O' : Sheaf J CommRingCat.{w}} (f : O ⟶ O') : Prop :=
  IsFlat ((_root_.SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat RingCat)).map f)).obj
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O')))

end AlgebraicGeometry.SheafOfModules
