/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposCommRingImageAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction

/-!
# The inverse and direct image of sheaves of commutative rings

Let `f` be a morphism of topoi.

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackCommRingSheafFunctor`: the action on sheaves of commutative
  rings of a functor of sheaves of sets that preserves finite products.
* `DCAG.Sheaves.ToposPushforward.commRingImageAdjunction`: the adjunction of `f⁻¹` and `f_*` on
  sheaves of commutative rings.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor Opposite
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

section FullyFaithful

variable {C : Type uu} [Category.{vv} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]

/-- Forgetting commutativity is fully faithful on sheaves, because it is fully faithful on
commutative rings. -/
noncomputable def fullyFaithfulForgetCommRingSheaf :
    (sheafCompose J (forget₂ CommRingCat.{ww} RingCat.{ww})).FullyFaithful :=
  fullyFaithfulSheafCompose J (Functor.FullyFaithful.ofFullyFaithful _)

end FullyFaithful

section CommRingPullback

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]

omit [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})] in
/-- The sections of the underlying sheaf of rings of a sheaf of commutative rings commute. -/
lemma commRingSheaf_mul_comm (O : Sheaf K CommRingCat.{ww'}) (X : Dᵒᵖ)
    (a b : (Sheaf.sectionsFunctor K X).obj (Sheaf.ringSheaf (SheafOfModules.Tensor.ringSheaf O))) :
    a * b = b * a :=
  mul_comm (G := ToType (O.obj.obj X)) a b

/-- The inverse image of a sheaf of commutative rings along a finite-product-preserving functor of
sheaves of sets. -/
noncomputable def pullbackCommRingSheaf (O : Sheaf K CommRingCat.{ww'}) :
    Sheaf J CommRingCat.{ww} :=
  ⟨inverseImageCommRingPresheaf J Φ (SheafOfModules.Tensor.ringSheaf O) (commRingSheaf_mul_comm O),
    Presheaf.isSheaf_of_isSheaf_comp J _ (forget₂ CommRingCat.{ww} RingCat.{ww})
      (pullbackRingSheaf J Φ (SheafOfModules.Tensor.ringSheaf O)).property⟩

/-- The inverse image of a morphism of sheaves of commutative rings: the inverse image of the
underlying morphism of sheaves of rings, read back through full faithfulness. -/
noncomputable def pullbackCommRingSheafMap {O O' : Sheaf K CommRingCat.{ww'}} (a : O ⟶ O') :
    pullbackCommRingSheaf J Φ O ⟶ pullbackCommRingSheaf J Φ O' :=
  (fullyFaithfulForgetCommRingSheaf J).preimage
    (pullbackRingSheafMap J Φ ((DCAG.forgetCommRingSheaf K).map a))

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- The underlying morphism of sheaves of rings of the inverse image of a morphism of sheaves of
commutative rings is the inverse image of its underlying morphism of sheaves of rings. -/
@[simp]
lemma forgetCommRingSheaf_map_pullbackCommRingSheafMap
    {O O' : Sheaf K CommRingCat.{ww'}} (a : O ⟶ O') :
    (DCAG.forgetCommRingSheaf J).map (pullbackCommRingSheafMap J Φ a) =
      pullbackRingSheafMap J Φ ((DCAG.forgetCommRingSheaf K).map a) :=
  (fullyFaithfulForgetCommRingSheaf J).map_preimage _

/-- The inverse image of sheaves of commutative rings along a finite-product-preserving functor
of sheaves of sets, as a functor. -/
noncomputable def pullbackCommRingSheafFunctor :
    Sheaf K CommRingCat.{ww'} ⥤ Sheaf J CommRingCat.{ww} where
  obj O := pullbackCommRingSheaf J Φ O
  map a := pullbackCommRingSheafMap J Φ a
  map_id O := by
    refine (fullyFaithfulForgetCommRingSheaf J).map_injective ?_
    exact (forgetCommRingSheaf_map_pullbackCommRingSheafMap ..).trans
      ((congrArg (pullbackRingSheafMap J Φ) ((forgetCommRingSheaf K).map_id O)).trans
        ((pullbackRingSheafMap_id ..).trans
          ((forgetCommRingSheaf J).map_id (pullbackCommRingSheaf J Φ O)).symm))
  map_comp a b := by
    refine (fullyFaithfulForgetCommRingSheaf J).map_injective ?_
    refine (forgetCommRingSheaf_map_pullbackCommRingSheafMap ..).trans
      ((congrArg (pullbackRingSheafMap J Φ) ((forgetCommRingSheaf K).map_comp a b)).trans
        ((pullbackRingSheafMap_comp ..).trans ?_))
    exact (((forgetCommRingSheaf J).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (forgetCommRingSheaf_map_pullbackCommRingSheafMap ..)
        (forgetCommRingSheaf_map_pullbackCommRingSheafMap ..))).symm

/-- On objects, `pullbackCommRingSheafFunctor` is `pullbackCommRingSheaf`. -/
@[simp]
lemma pullbackCommRingSheafFunctor_obj (O : Sheaf K CommRingCat.{ww'}) :
    (pullbackCommRingSheafFunctor J Φ).obj O = pullbackCommRingSheaf J Φ O := rfl

/-- On morphisms, `pullbackCommRingSheafFunctor` is `pullbackCommRingSheafMap`. -/
@[simp]
lemma pullbackCommRingSheafFunctor_map {O O' : Sheaf K CommRingCat.{ww'}} (a : O ⟶ O') :
    (pullbackCommRingSheafFunctor J Φ).map a = pullbackCommRingSheafMap J Φ a := rfl

/-- Forgetting commutativity commutes with the inverse image, as a natural isomorphism. It is
the identity in each component. -/
noncomputable def forgetCommRingSheafCompPullbackIso :
    DCAG.forgetCommRingSheaf K ⋙ pullbackRingSheafFunctor J Φ ≅
      pullbackCommRingSheafFunctor J Φ ⋙ DCAG.forgetCommRingSheaf J :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun a ↦ by
    simp only [CategoryTheory.Functor.comp_map, Iso.refl_hom,
      pullbackRingSheafFunctor_map, pullbackCommRingSheafFunctor_map]
    exact (forgetCommRingSheaf_map_pullbackCommRingSheafMap J Φ a).symm)

end CommRingPullback

/-! ## Comparison with restriction along a continuous functor of sites -/

section CommRingRestriction

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K CommRingCat.{ww})

/-- The ring structure on the sections over `X` of the inverse image along restriction is that on
the sections of `O` over the image of `X`. -/
noncomputable def restrictionCommRingHom (X : Cᵒᵖ) :
    (pullbackCommRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O).obj.obj X ⟶
      ((G.sheafPushforwardContinuous CommRingCat.{ww} J K).obj O).obj.obj X :=
  letI := inverseImageSectionsCommRing J (G.sheafPushforwardContinuous (Type ww) J K)
    (SheafOfModules.Tensor.ringSheaf O) (commRingSheaf_mul_comm O) X
  CommRingCat.ofHom
    { toFun := id
      map_add' := fun x y ↦
        Sheaf.sectionsFunctor_map_ringAddHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X) x y
      map_mul' := fun x y ↦
        Sheaf.sectionsFunctor_map_ringMulHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X) x y
      map_zero' :=
        Sheaf.sectionsFunctor_map_ringZeroHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X)
          default
      map_one' :=
        Sheaf.sectionsFunctor_map_ringOneHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X)
          default }

/-- The same identity, read as a ring homomorphism in the other direction. -/
noncomputable def restrictionCommRingHomInv (X : Cᵒᵖ) :
    ((G.sheafPushforwardContinuous CommRingCat.{ww} J K).obj O).obj.obj X ⟶
      (pullbackCommRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O).obj.obj X :=
  letI := inverseImageSectionsCommRing J (G.sheafPushforwardContinuous (Type ww) J K)
    (SheafOfModules.Tensor.ringSheaf O) (commRingSheaf_mul_comm O) X
  CommRingCat.ofHom
    { toFun := id
      map_add' := fun x y ↦
        (Sheaf.sectionsFunctor_map_ringAddHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X) x
          y).symm
      map_mul' := fun x y ↦
        (Sheaf.sectionsFunctor_map_ringMulHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X) x
          y).symm
      map_zero' :=
        (Sheaf.sectionsFunctor_map_ringZeroHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X)
          default).symm
      map_one' :=
        (Sheaf.sectionsFunctor_map_ringOneHom (SheafOfModules.Tensor.ringSheaf O) (G.op.obj X)
          default).symm }

/-- The inverse image of a sheaf of commutative rings along the restriction functor of `G` is its
restriction along `G`. -/
noncomputable def restrictionCommRingIso :
    pullbackCommRingSheaf J (G.sheafPushforwardContinuous (Type ww) J K) O ≅
      (G.sheafPushforwardContinuous CommRingCat.{ww} J K).obj O where
  hom :=
    { hom :=
        { app := fun X ↦ restrictionCommRingHom J K G O X
          naturality := fun _ _ _ ↦ rfl } }
  inv :=
    { hom :=
        { app := fun X ↦ restrictionCommRingHomInv J K G O X
          naturality := fun _ _ _ ↦ rfl } }
  hom_inv_id := rfl
  inv_hom_id := rfl

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})] in
/-- Forgetting commutativity carries the comparison to the ring-valued comparison. -/
lemma forgetCommRingSheaf_map_restrictionCommRingIso_hom :
    (DCAG.forgetCommRingSheaf J).map (restrictionCommRingIso J K G O).hom =
      (restrictionRingIso J K G (SheafOfModules.Tensor.ringSheaf O)).hom :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})] in
/-- The comparison of the inverse image with restriction is the identity on underlying sheaves
of sets. -/
@[simp]
lemma restrictionCommRingIso_hom_forget [J.HasSheafCompose (forget CommRingCat.{ww})]
    [K.HasSheafCompose (forget CommRingCat.{ww})] :
    (sheafCompose J (forget CommRingCat.{ww})).map (restrictionCommRingIso J K G O).hom =
      𝟙 ((G.sheafPushforwardContinuous (Type ww) J K).obj
        ((sheafCompose K (forget CommRingCat.{ww})).obj O)) :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})] in
/-- The inverse comparison is also the identity on underlying sheaves of sets. -/
@[simp]
lemma restrictionCommRingIso_inv_forget [J.HasSheafCompose (forget CommRingCat.{ww})]
    [K.HasSheafCompose (forget CommRingCat.{ww})] :
    (sheafCompose J (forget CommRingCat.{ww})).map (restrictionCommRingIso J K G O).inv =
      𝟙 ((G.sheafPushforwardContinuous (Type ww) J K).obj
        ((sheafCompose K (forget CommRingCat.{ww})).obj O)) :=
  rfl

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- The comparison with restriction is natural in the sheaf of commutative rings. -/
lemma restrictionCommRingIso_naturality {O O' : Sheaf K CommRingCat.{ww}} (a : O ⟶ O') :
    pullbackCommRingSheafMap J (G.sheafPushforwardContinuous (Type ww) J K) a ≫
        (restrictionCommRingIso J K G O').hom =
      (restrictionCommRingIso J K G O).hom ≫
        (G.sheafPushforwardContinuous CommRingCat.{ww} J K).map a := by
  refine (fullyFaithfulForgetCommRingSheaf J).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    forgetCommRingSheaf_map_pullbackCommRingSheafMap,
    forgetCommRingSheaf_map_restrictionCommRingIso_hom,
    forgetCommRingSheaf_map_restrictionCommRingIso_hom]
  exact restrictionRingIso_naturality J K G ((DCAG.forgetCommRingSheaf K).map a)

end CommRingRestriction

section CommRingMapForget

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]

/-- On underlying sheaves of *sets*, the inverse image of a morphism of sheaves of commutative rings
is `Φ` of its underlying morphism of sheaves of sets. -/
@[simp]
lemma underlyingRingSheaf_map_pullbackCommRingSheafMap {O O' : Sheaf K CommRingCat.{ww'}}
    (a : O ⟶ O') :
    (sheafCompose J (forget CommRingCat.{ww})).map (pullbackCommRingSheafMap J Φ a) =
      Φ.map ((sheafCompose K (forget CommRingCat.{ww'})).map a) :=
  (congrArg (fun m ↦ (sheafCompose J (forget RingCat.{ww})).map m)
      (forgetCommRingSheaf_map_pullbackCommRingSheafMap J Φ a)).trans
    (ringSheafMap_pullbackRingSheafMap J Φ ((DCAG.forgetCommRingSheaf K).map a))

end CommRingMapForget

end DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.ToposPushforward

open DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

section CommRingImageAdjunction

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

/-- The inverse image of sheaves of commutative rings along a morphism of topoi. -/
noncomputable abbrev inverseImageCommRingFunctor :
    Sheaf K CommRingCat.{ww'} ⥤ Sheaf J CommRingCat.{ww} :=
  pullbackCommRingSheafFunctor J f.inverseImage

/-- The direct image of sheaves of commutative rings along a morphism of topoi. -/
noncomputable abbrev pushforwardCommRingFunctor :
    Sheaf J CommRingCat.{ww} ⥤ Sheaf K CommRingCat.{ww'} :=
  pullbackCommRingSheafFunctor K f.pushforward

/-- The inverse image of sheaves of commutative rings along a morphism of topoi is left adjoint to
the direct image. -/
noncomputable def commRingImageAdjunction :
    inverseImageCommRingFunctor f ⊣ pushforwardCommRingFunctor f :=
  Adjunction.restrictFullyFaithful (ringImageAdjunction f)
    (fullyFaithfulForgetCommRingSheaf K) (fullyFaithfulForgetCommRingSheaf J)
    (forgetCommRingSheafCompPullbackIso J f.inverseImage)
    (forgetCommRingSheafCompPullbackIso K f.pushforward)

end CommRingImageAdjunction

end DCAG.Sheaves.ToposPushforward

end
