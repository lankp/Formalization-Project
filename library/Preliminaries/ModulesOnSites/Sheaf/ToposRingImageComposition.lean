/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposRingImageComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction

/-!
# Successive inverse images of sheaves of rings

Let `Φ₁` and `Φ₂` be composable functors between categories of sheaves of sets that preserve finite
products.

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackRingSheafComp`: the image of a sheaf of rings under `Φ₁` and
  `Φ₂` in succession is that under `Φ₁ ⋙ Φ₂`.
* `DCAG.Sheaves.ToposPullback.pullbackCommRingSheafFunctorComp`: the same for sheaves of commutative
  rings, as an isomorphism of functors.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sheaves.ToposPullback

universe ww vv uu vv₁ uu₁ vv₂ uu₂

/-! ## The comparison isomorphism for sheaves of rings -/

section RingCompIso

variable {C₁ : Type uu₁} [Category.{vv₁} C₁] {C₂ : Type uu₂} [Category.{vv₂} C₂]
  {D : Type uu} [Category.{vv} D]
  (J₁ : GrothendieckTopology C₁) (J₂ : GrothendieckTopology C₂) {K : GrothendieckTopology D}
  [J₁.HasSheafCompose (forget RingCat.{ww})] [J₂.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww})]
  (Φ₁ : Sheaf K (Type ww) ⥤ Sheaf J₁ (Type ww)) [PreservesFiniteProducts Φ₁]
  (Φ₂ : Sheaf J₁ (Type ww) ⥤ Sheaf J₂ (Type ww)) [PreservesFiniteProducts Φ₂]
  (R : Sheaf K RingCat.{ww})

/-- Over an object of the target site, the identity map of sections is a ring homomorphism from the
inverse image of `R` taken in two steps to the inverse image taken along the composite. -/
noncomputable def pullbackRingSheafCompRingHom (X : C₂ᵒᵖ) :
    (pullbackRingSheaf J₂ Φ₂ (pullbackRingSheaf J₁ Φ₁ R)).obj.obj X ⟶
      (pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R).obj.obj X :=
  letI := Sheaf.ringObjRing (pullbackRingSheaf J₁ Φ₁ R) (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X)
  letI := Sheaf.ringObjRing R ((Φ₁ ⋙ Φ₂) ⋙ Sheaf.sectionsFunctor J₂ X)
  RingCat.ofHom
    { toFun := id
      map_add' := fun x y ↦ DCAG.Sheaves.ToposPushforward.ringAddObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X) x y
      map_mul' := fun x y ↦ DCAG.Sheaves.ToposPushforward.ringMulObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X) x y
      map_zero' := DCAG.Sheaves.ToposPushforward.ringZeroObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X)
      map_one' := DCAG.Sheaves.ToposPushforward.ringOneObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X) }

/-- The same identity, read as a ring homomorphism in the other direction. -/
noncomputable def pullbackRingSheafCompRingHomInv (X : C₂ᵒᵖ) :
    (pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R).obj.obj X ⟶
      (pullbackRingSheaf J₂ Φ₂ (pullbackRingSheaf J₁ Φ₁ R)).obj.obj X :=
  letI := Sheaf.ringObjRing (pullbackRingSheaf J₁ Φ₁ R) (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X)
  letI := Sheaf.ringObjRing R ((Φ₁ ⋙ Φ₂) ⋙ Sheaf.sectionsFunctor J₂ X)
  RingCat.ofHom
    { toFun := id
      map_add' := fun x y ↦ (DCAG.Sheaves.ToposPushforward.ringAddObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X) x y).symm
      map_mul' := fun x y ↦ (DCAG.Sheaves.ToposPushforward.ringMulObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X) x y).symm
      map_zero' := (DCAG.Sheaves.ToposPushforward.ringZeroObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X)).symm
      map_one' := (DCAG.Sheaves.ToposPushforward.ringOneObj_comp J₁ Φ₁ R
        (Φ₂ ⋙ Sheaf.sectionsFunctor J₂ X)).symm }

/-- The comparison morphism from the inverse image of a sheaf of rings taken in two steps to
the inverse image taken along the composite. It is the identity on sections. -/
noncomputable def pullbackRingSheafCompHom :
    pullbackRingSheaf J₂ Φ₂ (pullbackRingSheaf J₁ Φ₁ R) ⟶
      pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R where
  hom :=
    { app := fun X ↦ pullbackRingSheafCompRingHom J₁ J₂ Φ₁ Φ₂ R X
      naturality := fun _ _ _ ↦ rfl }

/-- The comparison morphism in the other direction. -/
noncomputable def pullbackRingSheafCompInv :
    pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R ⟶
      pullbackRingSheaf J₂ Φ₂ (pullbackRingSheaf J₁ Φ₁ R) where
  hom :=
    { app := fun X ↦ pullbackRingSheafCompRingHomInv J₁ J₂ Φ₁ Φ₂ R X
      naturality := fun _ _ _ ↦ rfl }

/-- Inverse images of sheaves of rings compose: transporting the ring structure along `Φ₁` and then
along `Φ₂` gives the same sheaf of rings as transporting it along `Φ₁ ⋙ Φ₂` in one step. -/
noncomputable def pullbackRingSheafComp :
    pullbackRingSheaf J₂ Φ₂ (pullbackRingSheaf J₁ Φ₁ R) ≅
      pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R where
  hom := pullbackRingSheafCompHom J₁ J₂ Φ₁ Φ₂ R
  inv := pullbackRingSheafCompInv J₁ J₂ Φ₁ Φ₂ R
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The comparison isomorphism is the identity on underlying sheaves of sets. -/
@[simp]
lemma sheafCompose_map_pullbackRingSheafComp_hom :
    (sheafCompose J₂ (forget RingCat.{ww})).map (pullbackRingSheafComp J₁ J₂ Φ₁ Φ₂ R).hom =
      𝟙 (Sheaf.ringSheaf (pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R)) :=
  rfl

/-- The inverse comparison is also the identity on underlying sheaves of sets. -/
@[simp]
lemma sheafCompose_map_pullbackRingSheafComp_inv :
    (sheafCompose J₂ (forget RingCat.{ww})).map (pullbackRingSheafComp J₁ J₂ Φ₁ Φ₂ R).inv =
      𝟙 (Sheaf.ringSheaf (pullbackRingSheaf J₂ (Φ₁ ⋙ Φ₂) R)) :=
  rfl

/-- The comparison isomorphism is natural in the sheaf of rings. -/
lemma pullbackRingSheafComp_naturality {R₁ R₂ : Sheaf K RingCat.{ww}} (a : R₁ ⟶ R₂) :
    pullbackRingSheafMap J₂ Φ₂ (pullbackRingSheafMap J₁ Φ₁ a) ≫
        (pullbackRingSheafComp J₁ J₂ Φ₁ Φ₂ R₂).hom =
      (pullbackRingSheafComp J₁ J₂ Φ₁ Φ₂ R₁).hom ≫ pullbackRingSheafMap J₂ (Φ₁ ⋙ Φ₂) a := by
  have h : Φ₂.map ((sheafCompose J₁ (forget RingCat.{ww})).map (pullbackRingSheafMap J₁ Φ₁ a)) =
      Φ₂.map (Φ₁.map ((sheafCompose K (forget RingCat.{ww})).map a)) :=
    congrArg (fun m ↦ Φ₂.map m) (ringSheafMap_pullbackRingSheafMap J₁ Φ₁ a)
  refine (sheafCompose J₂ (forget RingCat.{ww})).map_injective
    (Sheaf.hom_ext_sections fun X s ↦ ?_)
  exact congrFun (congrArg (fun m ↦ m.hom.app X) h) s

end RingCompIso

/-! ## The comparison isomorphism for sheaves of commutative rings -/

section CommRingCompIso

variable {C₁ : Type uu₁} [Category.{vv₁} C₁] {C₂ : Type uu₂} [Category.{vv₂} C₂]
  {D : Type uu} [Category.{vv} D]
  (J₁ : GrothendieckTopology C₁) (J₂ : GrothendieckTopology C₂) {K : GrothendieckTopology D}
  [J₁.HasSheafCompose (forget RingCat.{ww})] [J₂.HasSheafCompose (forget RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww})]
  [J₁.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J₂.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  (Φ₁ : Sheaf K (Type ww) ⥤ Sheaf J₁ (Type ww)) [PreservesFiniteProducts Φ₁]
  (Φ₂ : Sheaf J₁ (Type ww) ⥤ Sheaf J₂ (Type ww)) [PreservesFiniteProducts Φ₂]

/-- Inverse images of sheaves of commutative rings compose. -/
noncomputable def pullbackCommRingSheafComp (O : Sheaf K CommRingCat.{ww}) :
    pullbackCommRingSheaf J₂ Φ₂ (pullbackCommRingSheaf J₁ Φ₁ O) ≅
      pullbackCommRingSheaf J₂ (Φ₁ ⋙ Φ₂) O :=
  (fullyFaithfulForgetCommRingSheaf J₂).preimageIso
    (pullbackRingSheafComp J₁ J₂ Φ₁ Φ₂ (SheafOfModules.Tensor.ringSheaf O))

omit [J₂.HasSheafCompose (forget RingCat.{ww})] [J₁.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- Forgetting commutativity carries the comparison to the ring-valued comparison. -/
@[simp]
lemma forgetCommRingSheaf_map_pullbackCommRingSheafComp_hom (O : Sheaf K CommRingCat.{ww}) :
    (DCAG.forgetCommRingSheaf J₂).map (pullbackCommRingSheafComp J₁ J₂ Φ₁ Φ₂ O).hom =
      (pullbackRingSheafComp J₁ J₂ Φ₁ Φ₂ (SheafOfModules.Tensor.ringSheaf O)).hom :=
  (fullyFaithfulForgetCommRingSheaf J₂).map_preimage _

/-- The comparison isomorphism is natural in the sheaf of commutative rings. -/
lemma pullbackCommRingSheafComp_naturality {O O' : Sheaf K CommRingCat.{ww}} (a : O ⟶ O') :
    pullbackCommRingSheafMap J₂ Φ₂ (pullbackCommRingSheafMap J₁ Φ₁ a) ≫
        (pullbackCommRingSheafComp J₁ J₂ Φ₁ Φ₂ O').hom =
      (pullbackCommRingSheafComp J₁ J₂ Φ₁ Φ₂ O).hom ≫
        pullbackCommRingSheafMap J₂ (Φ₁ ⋙ Φ₂) a := by
  refine (fullyFaithfulForgetCommRingSheaf J₂).map_injective ?_
  simp only [Functor.map_comp, forgetCommRingSheaf_map_pullbackCommRingSheafComp_hom,
    forgetCommRingSheaf_map_pullbackCommRingSheafMap]
  exact pullbackRingSheafComp_naturality J₁ J₂ Φ₁ Φ₂ ((DCAG.forgetCommRingSheaf K).map a)

/-- Inverse images of sheaves of commutative rings compose, as a natural isomorphism of the
inverse-image functors. -/
noncomputable def pullbackCommRingSheafFunctorComp :
    pullbackCommRingSheafFunctor J₁ Φ₁ ⋙ pullbackCommRingSheafFunctor J₂ Φ₂ ≅
      pullbackCommRingSheafFunctor J₂ (Φ₁ ⋙ Φ₂) :=
  NatIso.ofComponents (fun O ↦ pullbackCommRingSheafComp J₁ J₂ Φ₁ Φ₂ O)
    (fun a ↦ pullbackCommRingSheafComp_naturality J₁ J₂ Φ₁ Φ₂ a)

omit [J₂.HasSheafCompose (forget RingCat.{ww})] [J₁.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The comparison of the two iterated inverse images is the identity on underlying sheaves of
sets. -/
@[simp]
lemma forget_map_pullbackCommRingSheafComp_hom
    [J₂.HasSheafCompose (forget CommRingCat.{ww})] [K.HasSheafCompose (forget CommRingCat.{ww})]
    (O : Sheaf K CommRingCat.{ww}) :
    (sheafCompose J₂ (forget CommRingCat.{ww})).map
        (pullbackCommRingSheafComp J₁ J₂ Φ₁ Φ₂ O).hom =
      𝟙 ((sheafCompose J₂ (forget CommRingCat.{ww})).obj
        (pullbackCommRingSheaf J₂ (Φ₁ ⋙ Φ₂) O)) := by
  refine Sheaf.hom_ext_sections fun X s ↦ ?_
  change RingCat.Hom.hom
    ((((DCAG.forgetCommRingSheaf J₂).map
      (pullbackCommRingSheafComp J₁ J₂ Φ₁ Φ₂ O).hom).hom.app X)) s = s
  exact congrArg (fun t ↦ RingCat.Hom.hom (t.hom.app X) s)
    (forgetCommRingSheaf_map_pullbackCommRingSheafComp_hom ..)

end CommRingCompIso

end DCAG.Sheaves.ToposPullback

end
