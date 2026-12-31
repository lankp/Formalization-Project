/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Simplicial/ComponentRingedTopos/CommRingPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction

/-!
# The inverse image of sheaves of commutative rings as a functor of the pullback

For a functor `Φ` between categories of sheaves of sets that preserves finite products,
`pullbackCommRingSheaf J Φ 𝒪` is `Φ 𝒪` with the ring operations carried over. A natural
transformation `Φ ⟶ Φ'` induces a morphism of these sheaves of rings.

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackCommRingSheafMapOfNatTrans`: the morphism of sheaves of rings
  induced by a natural transformation.
* `DCAG.Sheaves.ToposPullback.pullbackCommRingSheafIsoOfNatIso`,
  `DCAG.Sheaves.ToposPullback.pullbackCommRingSheafFunctorIsoOfNatIso`: the isomorphisms induced by
  a natural isomorphism.
* `DCAG.Sheaves.ToposPullback.restrictionCommRingNatIso`: for the restriction along a continuous
  functor, the inverse image is the restriction of sheaves of commutative rings.
* `DCAG.Sheaves.ToposPullback.pullbackCommRingSheafFunctorId`: for the identity, the inverse image
  is the identity.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

attribute [local implicit_reducible] pullbackCommRingSheafFunctor

section NatTransport

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  {Φ Φ' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ']

/-- The morphism of sheaves of commutative rings induced by a natural transformation `Φ ⟶ Φ'` of
functors that preserve finite products. -/
noncomputable def pullbackCommRingSheafMapOfNatTrans (e : Φ ⟶ Φ')
    (O : Sheaf K CommRingCat.{ww'}) :
    pullbackCommRingSheaf J Φ O ⟶ pullbackCommRingSheaf J Φ' O :=
  ⟨{ app := fun X ↦
       letI := inverseImageSectionsCommRing J Φ (SheafOfModules.Tensor.ringSheaf O)
         (commRingSheaf_mul_comm O) X
       letI := inverseImageSectionsCommRing J Φ' (SheafOfModules.Tensor.ringSheaf O)
         (commRingSheaf_mul_comm O) X
       CommRingCat.ofHom (Sheaf.ringObjHom (SheafOfModules.Tensor.ringSheaf O)
         (Functor.whiskerRight e (Sheaf.sectionsFunctor J X)))
     naturality := fun _ _ g ↦
       CommRingCat.hom_ext (RingHom.ext fun x ↦
         (Functor.natTrans_app_map_apply (Sheaf.sectionsRestrict g)
           (e.app (Sheaf.ringSheaf (SheafOfModules.Tensor.ringSheaf O))) x).symm) }⟩

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})] in
/-- The identity natural transformation induces the identity. -/
lemma pullbackCommRingSheafMapOfNatTrans_id (O : Sheaf K CommRingCat.{ww'}) :
    pullbackCommRingSheafMapOfNatTrans J (𝟙 Φ) O = 𝟙 (pullbackCommRingSheaf J Φ O) :=
  rfl

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})] in
/-- A composite of natural transformations induces the composite of the induced morphisms. -/
lemma pullbackCommRingSheafMapOfNatTrans_comp
    {Φ'' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)} [PreservesFiniteProducts Φ'']
    (a : Φ ⟶ Φ') (b : Φ' ⟶ Φ'') (O : Sheaf K CommRingCat.{ww'}) :
    pullbackCommRingSheafMapOfNatTrans J (a ≫ b) O =
      pullbackCommRingSheafMapOfNatTrans J a O ≫ pullbackCommRingSheafMapOfNatTrans J b O :=
  rfl

/-- The isomorphism of sheaves of commutative rings induced by a natural isomorphism `Φ ≅ Φ'` of
functors that preserve finite products. -/
noncomputable def pullbackCommRingSheafIsoOfNatIso (e : Φ ≅ Φ')
    (O : Sheaf K CommRingCat.{ww'}) :
    pullbackCommRingSheaf J Φ O ≅ pullbackCommRingSheaf J Φ' O where
  hom := pullbackCommRingSheafMapOfNatTrans J e.hom O
  inv := pullbackCommRingSheafMapOfNatTrans J e.inv O
  hom_inv_id := by
    rw [← pullbackCommRingSheafMapOfNatTrans_comp, e.hom_inv_id,
      pullbackCommRingSheafMapOfNatTrans_id]
  inv_hom_id := by
    rw [← pullbackCommRingSheafMapOfNatTrans_comp, e.inv_hom_id,
      pullbackCommRingSheafMapOfNatTrans_id]

section Forget

variable [J.HasSheafCompose (forget CommRingCat.{ww})]
  [K.HasSheafCompose (forget CommRingCat.{ww'})]

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})] in
/-- On underlying sheaves of sets, the isomorphism induced by a natural isomorphism `e` is `e`. -/
@[simp]
lemma pullbackCommRingSheafIsoOfNatIso_hom_forget (e : Φ ≅ Φ')
    (O : Sheaf K CommRingCat.{ww'}) :
    (sheafCompose J (forget CommRingCat.{ww})).map
        (pullbackCommRingSheafIsoOfNatIso J e O).hom =
      e.hom.app ((sheafCompose K (forget CommRingCat.{ww'})).obj O) :=
  rfl

/-- The isomorphism of functors on sheaves of commutative rings induced by a natural isomorphism `Φ
≅ Φ'`. -/
noncomputable def pullbackCommRingSheafFunctorIsoOfNatIso (e : Φ ≅ Φ') :
    pullbackCommRingSheafFunctor J Φ ≅ pullbackCommRingSheafFunctor J Φ' :=
  NatIso.ofComponents (pullbackCommRingSheafIsoOfNatIso J e) fun a ↦ by
    refine (sheafCompose J (forget CommRingCat.{ww})).map_injective ?_
    simp only [CategoryTheory.Functor.map_comp, pullbackCommRingSheafFunctor_map,
      underlyingRingSheaf_map_pullbackCommRingSheafMap, pullbackCommRingSheafIsoOfNatIso_hom_forget]
    exact e.hom.naturality _

/-- The component of `pullbackCommRingSheafFunctorIsoOfNatIso J e` at `O` is
`pullbackCommRingSheafIsoOfNatIso J e O`. -/
@[simp]
lemma pullbackCommRingSheafFunctorIsoOfNatIso_hom_app (e : Φ ≅ Φ')
    (O : Sheaf K CommRingCat.{ww'}) :
    (pullbackCommRingSheafFunctorIsoOfNatIso J e).hom.app O =
      (pullbackCommRingSheafIsoOfNatIso J e O).hom :=
  rfl

end Forget

end NatTransport

section Restriction

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K]

/-- For a continuous functor of sites, the inverse image of sheaves of commutative rings along the
restriction of sheaves of sets is the restriction of sheaves of commutative rings. -/
noncomputable def restrictionCommRingNatIso :
    pullbackCommRingSheafFunctor J (G.sheafPushforwardContinuous (Type ww) J K) ≅
      G.sheafPushforwardContinuous CommRingCat.{ww} J K :=
  NatIso.ofComponents (restrictionCommRingIso J K G) (restrictionCommRingIso_naturality J K G)

/-- The component of `restrictionCommRingNatIso J K G` at `O` is `restrictionCommRingIso J K G O`.
-/
@[simp]
lemma restrictionCommRingNatIso_hom_app (O : Sheaf K CommRingCat.{ww}) :
    (restrictionCommRingNatIso J K G).hom.app O = (restrictionCommRingIso J K G O).hom :=
  rfl

end Restriction

section Identity

variable {C : Type uu} [Category.{vv} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]

/-- The inverse image of sheaves of commutative rings along the identity is the identity. -/
noncomputable def pullbackCommRingSheafFunctorId :
    pullbackCommRingSheafFunctor J (𝟭 (Sheaf J (Type ww))) ≅ 𝟭 (Sheaf J CommRingCat.{ww}) :=
  restrictionCommRingNatIso J J (𝟭 C)

end Identity

end DCAG.Sheaves.ToposPullback

end
