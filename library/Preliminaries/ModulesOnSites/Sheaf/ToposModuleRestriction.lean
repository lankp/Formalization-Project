/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction

/-!
# The inverse image along a restriction functor

Let `G` be a continuous functor of sites. Restriction of sheaves of sets along `G` preserves finite
products and acts on sheaves of modules.

## Main definitions

* `DCAG.Sheaves.ToposPullback.restrictionModuleIso`: this action is the restriction of sheaves of
  modules along `G`.

## References

* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor Opposite CategoryTheory.Sheaf

namespace DCAG.Sheaves.ToposPullback

universe ww vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K RingCat.{ww})

/-- Restriction of sheaves of modules along a continuous functor of sites: the pushforward of
sheaves of modules along `G` with the identity structure map. -/
noncomputable abbrev restrictionModules :
    SheafOfModules.{ww} O ⥤
      SheafOfModules.{ww} ((G.sheafPushforwardContinuous RingCat.{ww} J K).obj O) :=
  SheafOfModules.pushforward (F := G)
    (𝟙 ((G.sheafPushforwardContinuous RingCat.{ww} J K).obj O))

/-- The module structure on the sections over `X` of the inverse image of `F` is that on the
sections of `F` over `G X`. -/
noncomputable def restrictionModuleHom (F : SheafOfModules.{ww} O) (X : Cᵒᵖ) :
    (pullbackModuleObj J (G.sheafPushforwardContinuous (Type ww) J K) O F).val.obj X ⟶
      ((SheafOfModules.restrictScalars (restrictionRingIso J K G O).hom).obj
        ((restrictionModules J K G O).obj F)).val.obj X :=
  letI : Module ((pullbackRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O).obj.obj X)
      ((pullbackModuleAb J (G.sheafPushforwardContinuous (Type ww) J K) O F).obj X) :=
    moduleObjModule O F
      (G.sheafPushforwardContinuous (Type ww) J K ⋙ Sheaf.sectionsFunctor J X)
  ModuleCat.ofHom
    (X := ModuleCat.of
      ((pullbackRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O).obj.obj X)
      ((pullbackModuleAb J (G.sheafPushforwardContinuous (Type ww) J K) O F).obj X))
    (Y := (ModuleCat.restrictScalars ((restrictionRingIso J K G O).hom.hom.app X).hom).obj
      (((restrictionModules J K G O).obj F).val.obj X))
    { toFun := id
      map_add' := fun x y ↦ sectionsFunctor_map_moduleAddHom O F (G.op.obj X) x y
      map_smul' := fun r x ↦ sectionsFunctor_map_moduleSMulHom O F (G.op.obj X) r x }

/-- The same identity, read as a linear map in the other direction. -/
noncomputable def restrictionModuleHomInv (F : SheafOfModules.{ww} O) (X : Cᵒᵖ) :
    ((SheafOfModules.restrictScalars (restrictionRingIso J K G O).hom).obj
        ((restrictionModules J K G O).obj F)).val.obj X ⟶
      (pullbackModuleObj J (G.sheafPushforwardContinuous (Type ww) J K) O F).val.obj X :=
  letI : Module ((pullbackRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O).obj.obj X)
      ((pullbackModuleAb J (G.sheafPushforwardContinuous (Type ww) J K) O F).obj X) :=
    moduleObjModule O F
      (G.sheafPushforwardContinuous (Type ww) J K ⋙ Sheaf.sectionsFunctor J X)
  ModuleCat.ofHom
    (Y := ModuleCat.of
      ((pullbackRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O).obj.obj X)
      ((pullbackModuleAb J (G.sheafPushforwardContinuous (Type ww) J K) O F).obj X))
    (X := (ModuleCat.restrictScalars ((restrictionRingIso J K G O).hom.hom.app X).hom).obj
      (((restrictionModules J K G O).obj F).val.obj X))
    { toFun := id
      map_add' := fun x y ↦ (sectionsFunctor_map_moduleAddHom O F (G.op.obj X) x y).symm
      map_smul' := fun r x ↦ (sectionsFunctor_map_moduleSMulHom O F (G.op.obj X) r x).symm }

/-- The comparison of the inverse image with restriction, on the sections over one object. -/
noncomputable def restrictionModuleObjIso (F : SheafOfModules.{ww} O) (X : Cᵒᵖ) :
    (pullbackModuleObj J (G.sheafPushforwardContinuous (Type ww) J K) O F).val.obj X ≅
      ((SheafOfModules.restrictScalars (restrictionRingIso J K G O).hom).obj
        ((restrictionModules J K G O).obj F)).val.obj X where
  hom := restrictionModuleHom J K G O F X
  inv := restrictionModuleHomInv J K G O F X
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The comparison of the inverse image with restriction, on one sheaf of modules. -/
noncomputable def restrictionModuleSheafIso (F : SheafOfModules.{ww} O) :
    pullbackModuleObj J (G.sheafPushforwardContinuous (Type ww) J K) O F ≅
      (SheafOfModules.restrictScalars (restrictionRingIso J K G O).hom).obj
        ((restrictionModules J K G O).obj F) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (restrictionModuleObjIso J K G O F) (fun _ _ _ ↦ rfl))

/-- The inverse image of sheaves of modules along the restriction functor of `G` is the restriction
of sheaves of modules along `G`. -/
noncomputable def restrictionModuleIso :
    pullbackModuleFunctor J (G.sheafPushforwardContinuous (Type ww) J K) O ≅
      restrictionModules J K G O ⋙
        SheafOfModules.restrictScalars (restrictionRingIso J K G O).hom :=
  NatIso.ofComponents (restrictionModuleSheafIso J K G O) (fun _ ↦ rfl)

end DCAG.Sheaves.ToposPullback

end
