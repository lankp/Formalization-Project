/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforwardModules/CommRingModuleData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction

/-!
# Direct images of sheaves of modules over a sheaf of commutative rings

Let `f` be a morphism of topoi and `O` a sheaf of commutative rings on its source.

## Main definitions

* `DCAG.Sheaves.ToposPushforward.pushforwardCommRingForgetIso`: the sheaf of rings of `f_*O` is the
  direct image of the sheaf of rings of `O`.
* `DCAG.Sheaves.ToposPushforward.pushforwardCommRingModule`: the direct image from sheaves of
  `O`-modules to sheaves of `f_*O`-modules, with the maps that characterize its operations.

## References

* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1), the direct image of a sheaf
  of modules along a morphism of topoi.
* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV), that a morphism of topoi
  transports algebraic structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sheaves.ToposPushforward

open DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

section Forget

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget CommRingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  [K.HasSheafCompose (forget CommRingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

/-- The underlying sheaf of sets of the direct image of a sheaf of commutative rings is the direct
image of its underlying sheaf of sets, naturally in the sheaf. -/
noncomputable def pushforwardCommRingForgetIso :
    pushforwardCommRingFunctor f ⋙ sheafCompose K (forget CommRingCat.{ww'}) ≅
      sheafCompose J (forget CommRingCat.{ww}) ⋙ f.pushforward :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun a ↦
    (Category.comp_id _).trans
      ((underlyingRingSheaf_map_pullbackCommRingSheafMap K f.pushforward a).trans
        (Category.id_comp _).symm)

/-- Every component of the forward map of `pushforwardCommRingForgetIso` is the identity. -/
@[simp]
lemma pushforwardCommRingForgetIso_hom_app (O : Sheaf J CommRingCat.{ww}) :
    (pushforwardCommRingForgetIso f).hom.app O = 𝟙 _ :=
  rfl

/-- Every component of the inverse map of `pushforwardCommRingForgetIso` is the identity. -/
@[simp]
lemma pushforwardCommRingForgetIso_inv_app (O : Sheaf J CommRingCat.{ww}) :
    (pushforwardCommRingForgetIso f).inv.app O = 𝟙 _ :=
  rfl

end Forget

/-! ## The direct-image datum over a sheaf of commutative rings -/

/-- The data expressing that direct image along a morphism of topoi carries sheaves of modules over
a sheaf of commutative rings `O` to sheaves of modules over the direct image of `O`. -/
structure PushforwardCommRingModuleData
    {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [J.HasSheafCompose (forget RingCat.{ww})]
    [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
    [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
    [J.HasSheafCompose (forget CommRingCat.{ww})]
    [K.HasSheafCompose (forget RingCat.{ww'})]
    [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
    [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
    [K.HasSheafCompose (forget CommRingCat.{ww'})]
    (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
    (O : Sheaf J CommRingCat.{ww}) where
  /-- The direct-image sheaf of commutative rings. -/
  ring : Sheaf K CommRingCat.{ww'}
  /-- Direct image of modules, functorial in the module. -/
  moduleFunctor : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O) ⥤
    SheafOfModules.{ww'} (SheafOfModules.Tensor.ringSheaf ring)
  /-- Identification with the canonical direct image, as a sheaf of commutative rings. -/
  ringIso : ring ≅ (pushforwardCommRingFunctor f).obj O
  /-- The underlying sheaf of a pushed-forward module is naturally its direct-image sheaf. -/
  moduleIso : moduleFunctor ⋙ Sheaf.moduleSheafFunctor (SheafOfModules.Tensor.ringSheaf ring) ≅
    Sheaf.moduleSheafFunctor (SheafOfModules.Tensor.ringSheaf O) ⋙ f.pushforward
  /-- The canonical product comparison for the underlying ring and module sheaves. -/
  productIso (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) :
    f.pushforward.obj (DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G) ≅
      f.pushforward.obj (DCAG.underlyingRingSheaf J O) ⨯
        f.pushforward.obj (DCAG.underlyingModuleSheaf J G)
  /-- The first projection of the product comparison is the direct image of the first
  projection. -/
  productIso_hom_fst (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) :
    (productIso G).hom ≫ Limits.prod.fst =
      f.pushforward.map (Limits.prod.fst :
        DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G ⟶
          DCAG.underlyingRingSheaf J O)
  /-- The second projection of the product comparison is the direct image of the second
  projection. -/
  productIso_hom_snd (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) :
    (productIso G).hom ≫ Limits.prod.snd =
      f.pushforward.map (Limits.prod.snd :
        DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G ⟶
          DCAG.underlyingModuleSheaf J G)
  /-- Scalar multiplication on the original module, as a map of sheaves of sets. -/
  sourceAction (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) :
    DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G ⟶
      DCAG.underlyingModuleSheaf J G
  /-- The preceding map is the scalar multiplication belonging to the original module. -/
  sourceAction_apply (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) (X : Cᵒᵖ)
      (p : (DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G).obj.obj X) :
      (sourceAction G).hom.app X p =
        let r : (SheafOfModules.Tensor.ringSheaf O).obj.obj X :=
          (Limits.prod.fst :
            DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G ⟶
              DCAG.underlyingRingSheaf J O).hom.app X p
        let m : G.val.obj X :=
          (Limits.prod.snd :
            DCAG.underlyingRingSheaf J O ⨯ DCAG.underlyingModuleSheaf J G ⟶
              DCAG.underlyingModuleSheaf J G).hom.app X p
        r • m
  /-- Scalar multiplication on the pushed-forward module, as a map of sheaves of sets. -/
  action (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) :
    DCAG.underlyingRingSheaf K ring ⨯
      DCAG.underlyingModuleSheaf K (moduleFunctor.obj G) ⟶
        DCAG.underlyingModuleSheaf K (moduleFunctor.obj G)
  /-- The preceding map is the scalar multiplication belonging to the pushed-forward module. -/
  action_apply (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) (X : Dᵒᵖ)
      (p : (DCAG.underlyingRingSheaf K ring ⨯
        DCAG.underlyingModuleSheaf K (moduleFunctor.obj G)).obj.obj X) :
      (action G).hom.app X p =
        let r : (SheafOfModules.Tensor.ringSheaf ring).obj.obj X :=
          (Limits.prod.fst : DCAG.underlyingRingSheaf K ring ⨯
            DCAG.underlyingModuleSheaf K (moduleFunctor.obj G) ⟶
              DCAG.underlyingRingSheaf K ring).hom.app X p
        let m : (moduleFunctor.obj G).val.obj X :=
          (Limits.prod.snd : DCAG.underlyingRingSheaf K ring ⨯
            DCAG.underlyingModuleSheaf K (moduleFunctor.obj G) ⟶
              DCAG.underlyingModuleSheaf K (moduleFunctor.obj G)).hom.app X p
        r • m
  /-- Scalar multiplication after direct image is the product comparison followed by the direct
  image of the original scalar multiplication. -/
  action_eq (G : SheafOfModules.{ww} (SheafOfModules.Tensor.ringSheaf O)) :
    action G =
      Limits.prod.map
        ((sheafCompose K (forget CommRingCat.{ww'})).map ringIso.hom ≫
          (pushforwardCommRingForgetIso f).hom.app O) (moduleIso.hom.app G) ≫
        (productIso G).inv ≫ f.pushforward.map (sourceAction G) ≫
          moduleIso.inv.app G

namespace PushforwardCommRingModuleData

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget CommRingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  [K.HasSheafCompose (forget CommRingCat.{ww'})]
  {f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww'))}
  {O : Sheaf J CommRingCat.{ww}}

/-- The identification of the underlying sheaves of sets induced by the identification of the
direct-image ring with the canonical direct image. -/
noncomputable def underlyingRingIso (P : PushforwardCommRingModuleData J K f O) :
    DCAG.underlyingRingSheaf K P.ring ≅ f.pushforward.obj (DCAG.underlyingRingSheaf J O) :=
  (sheafCompose K (forget CommRingCat.{ww'})).mapIso P.ringIso ≪≫
    (pushforwardCommRingForgetIso f).app O

end PushforwardCommRingModuleData

section Construction

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget CommRingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  [K.HasSheafCompose (forget CommRingCat.{ww'})]

/-- The direct image of a sheaf of `O`-modules is a sheaf of modules over the sheaf of commutative
rings `f_*O`, functorially in the module. -/
noncomputable def pushforwardCommRingModule
    (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
    (O : Sheaf J CommRingCat.{ww}) : PushforwardCommRingModuleData J K f O where
  ring := (pushforwardCommRingFunctor f).obj O
  moduleFunctor := pushforwardModuleFunctor f (SheafOfModules.Tensor.ringSheaf O)
  ringIso := Iso.refl _
  moduleIso := Iso.refl _
  productIso G := pushforwardProdIso f (DCAG.underlyingRingSheaf J O)
    (DCAG.underlyingModuleSheaf J G)
  productIso_hom_fst G := pushforwardProdIso_hom_fst f _ _
  productIso_hom_snd G := pushforwardProdIso_hom_snd f _ _
  sourceAction G := Sheaf.moduleSMulHom (SheafOfModules.Tensor.ringSheaf O) G
  sourceAction_apply _ _ _ := rfl
  action G :=
    Sheaf.moduleSMulHom (SheafOfModules.Tensor.ringSheaf ((pushforwardCommRingFunctor f).obj O))
      ((pushforwardModuleFunctor f (SheafOfModules.Tensor.ringSheaf O)).obj G)
  action_apply _ _ _ := rfl
  action_eq G := by
    have h := PushforwardModuleData.action_eq f
      (pushforwardModule J K f (SheafOfModules.Tensor.ringSheaf O)) G
    simp only [pushforwardModule, Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id,
      pushforwardCommRingForgetIso_hom_app, NatTrans.id_app] at h ⊢
    exact h

end Construction

end DCAG.Sheaves.ToposPushforward

end
