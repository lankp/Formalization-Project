/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRingedObjectRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedComparison

/-!
# The associated module and the localization at an object of the small étale site

Let `S` be a scheme of a big étale site, `𝓕` an `𝒪_S`-module and `U` an object of the small étale
site of `S` with structure morphism `f : Y ⟶ S`. The associated module `(f^*𝓕)^a` on the small étale
site of `Y` is the restriction of `𝓕^a` along the equivalence of this site with the localization at
`U`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.objHom`: the structure morphism `f : Y ⟶ S` of an object `U`.
* `AlgebraicGeometry.SmallEtale.objToSmallEtaleOver`: the inclusion of the opens of `Y` into the
  localization of the small étale site of `S` at `U`.
* `AlgebraicGeometry.SmallEtale.objStarIso`: the isomorphism `f⁻¹(V) ≅ U ⨯ V`, natural in the open
  `V` of `S`.
* `AlgebraicGeometry.SmallEtale.associatedModuleObjIso`: the restriction of `𝓕^a` to the
  localization at `U` is the pullback of `f^*𝓕` from the small Zariski site of `Y`.
* `AlgebraicGeometry.SmallEtale.associatedModuleObjRestrictIso`: the restriction of `𝓕^a` to the
  small étale site of `Y` is `(f^*𝓕)^a`.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : SmallEtale B S hS)

/-- The structure morphism `f : Y ⟶ S` of an object `U` of the small étale site of `S`. -/
abbrev objHom : objScheme B S hS U ⟶ S := U.obj.hom.hom

/-- The inclusion of the opens of the scheme of `U` into the localization of the small étale site
of `S` at `U`. -/
noncomputable abbrev objToSmallEtaleOver : (objScheme B S hS U).Opens ⥤ Over U :=
  opensToSmallEtale B (objScheme B S hS U) (contains_objScheme B S hS U) ⋙
    (localizationEquivalence B S hS U).functor

/-- The inclusion of the opens of the scheme of `U` into the localization at `U` is continuous. -/
instance isContinuous_objToSmallEtaleOver :
    (objToSmallEtaleOver B S hS U).IsContinuous
      (Opens.grothendieckTopology ↥(objScheme B S hS U)) ((topology B S hS).over U) :=
  Functor.isContinuous_comp _ _ _
    (topology B (objScheme B S hS U) (contains_objScheme B S hS U)) _

/-- There is at most one morphism from an object of the localization at `U` to an open of the
scheme of `U`. -/
theorem subsingleton_hom_objToSmallEtaleOver (Z : Over U) (A : (objScheme B S hS U).Opens) :
    Subsingleton (Z ⟶ (objToSmallEtaleOver B S hS U).obj A) :=
  let := subsingleton_hom_opensToSmallEtale B (objScheme B S hS U)
    (contains_objScheme B S hS U) ((localizationEquivalence B S hS U).inverse.obj Z) A
  Equiv.subsingleton
    (((localizationEquivalence B S hS U).symm.toAdjunction.homEquiv Z
      ((opensToSmallEtale B (objScheme B S hS U)
        (contains_objScheme B S hS U)).obj A)).symm)

/-- There is at most one morphism from an object of the localization at `U` to the product of `U`
and an open of `S`. -/
theorem subsingleton_hom_starOpens (Z : Over U) (V : S.Opens) :
    Subsingleton (Z ⟶ (Over.star U).obj ((opensToSmallEtale B S hS).obj V)) :=
  let := subsingleton_hom_opensToSmallEtale B S hS ((Over.forget U).obj Z) V
  Equiv.subsingleton
    (((Over.forgetAdjStar U).homEquiv Z ((opensToSmallEtale B S hS).obj V)).symm)

/-- The structure morphism to `S` of an open of the scheme of `U`. -/
theorem objToSmallEtaleOver_obj_left_obj_hom_hom (A : (objScheme B S hS U).Opens) :
    ((objToSmallEtaleOver B S hS U).obj A).left.obj.hom.hom = A.ι ≫ objHom B S hS U := rfl

/-- An open of the scheme of `U` contained in the preimage of an open `V` of `S` has image in
`V`. -/
theorem range_le_of_le_preimage (V : S.Opens) (A : (objScheme B S hS U).Opens)
    (hA : A ≤ (Opens.map (objHom B S hS U).base).obj V) :
    Set.range ⇑(((objToSmallEtaleOver B S hS U).obj A).left.obj.hom.hom) ⊆ (V : Set ↥S) := by
  rintro x ⟨y, rfl⟩
  have hy : A.ι y ∈ (A : Set ↥(objScheme B S hS U)) := by
    rw [← Scheme.Opens.range_ι]
    exact ⟨y, rfl⟩
  exact hA hy

/-- The structure morphism to `S` of an object `Z` of the localization at `U` is `Z ⟶ U` followed
by the structure morphism of `U`. -/
theorem left_obj_hom_hom_eq (Z : Over U) :
    Z.left.obj.hom.hom = Z.hom.hom.left.hom ≫ objHom B S hS U := by
  rw [← ObjectProperty.FullSubcategory.comp_hom]
  exact congrArg (fun k : Z.left.obj.left ⟶ B.obj S hS ↦ k.hom) (Over.w Z.hom.hom).symm

/-- If an object of the localization at `U` has a morphism to an open `V` of `S`, then its image
in the scheme of `U` lies in the preimage of `V`. -/
theorem range_inverse_le_preimage (Z : Over U) (V : S.Opens)
    (g : Z.left ⟶ (opensToSmallEtale B S hS).obj V) :
    Set.range ⇑(((localizationEquivalence B S hS U).inverse.obj Z).obj.hom.hom)
      ⊆ (((Opens.map (objHom B S hS U).base).obj V) : Set ↥(objScheme B S hS U)) := by
  rintro x ⟨y, rfl⟩
  exact (congrArg (fun f : Z.left.obj.left.obj ⟶ S ↦ f y ∈ (V : Set S))
    (left_obj_hom_hom_eq B S hS U Z)).mp
      (BigEtaleOver.range_le_of_hom B S hS g.hom (Set.mem_range_self y))

/-- The morphism `f⁻¹(V) ⟶ U ⨯ V` in the localization at `U`, for an open `V` of `S`. -/
noncomputable def objStarHom (V : S.Opens) :
    (objToSmallEtaleOver B S hS U).obj ((Opens.map (objHom B S hS U).base).obj V) ⟶
      (Over.star U).obj ((opensToSmallEtale B S hS).obj V) :=
  (Over.forgetAdjStar U).homEquiv _ ((opensToSmallEtale B S hS).obj V)
    (homOfRangeLe B S hS V (range_le_of_le_preimage B S hS U V _ le_rfl))

/-- The morphism `U ⨯ V ⟶ f⁻¹(V)` in the localization at `U`, for an open `V` of `S`. -/
noncomputable def objStarInv (V : S.Opens) :
    (Over.star U).obj ((opensToSmallEtale B S hS).obj V) ⟶
      (objToSmallEtaleOver B S hS U).obj ((Opens.map (objHom B S hS U).base).obj V) :=
  ((localizationEquivalence B S hS U).counitIso.app
      ((Over.star U).obj ((opensToSmallEtale B S hS).obj V))).inv ≫
    (localizationEquivalence B S hS U).functor.map
      (homOfRangeLe B (objScheme B S hS U) (contains_objScheme B S hS U)
        ((Opens.map (objHom B S hS U).base).obj V)
        (range_inverse_le_preimage B S hS U
          ((Over.star U).obj ((opensToSmallEtale B S hS).obj V)) V prod.snd))

/-- The isomorphism `f⁻¹(V) ≅ U ⨯ V` in the localization at `U`, natural in the open `V` of `S`. -/
noncomputable def objStarIso :
    Opens.map (objHom B S hS U).base ⋙ objToSmallEtaleOver B S hS U ≅
      opensToSmallEtale B S hS ⋙ Over.star U :=
  NatIso.ofComponents
    (fun V ↦
      { hom := objStarHom B S hS U V
        inv := objStarInv B S hS U V
        hom_inv_id := Subsingleton.elim
          (h := subsingleton_hom_objToSmallEtaleOver B S hS U _ _) _ _
        inv_hom_id := Subsingleton.elim
          (h := subsingleton_hom_starOpens B S hS U _ V) _ _ })
    (fun {_ Y} _ ↦ Subsingleton.elim (h := subsingleton_hom_starOpens B S hS U _ Y) _ _)

/-- The isomorphism `f⁻¹(V) ≅ U ⨯ V` followed by the projection to `V` is the morphism
`f⁻¹(V) ⟶ V` over `S`. -/
theorem objStarIso_hom_app_left_comp_snd (V : S.Opens) :
    (((objStarIso B S hS U).hom.app V).left :
        ((objToSmallEtaleOver B S hS U).obj
          ((Opens.map (objHom B S hS U).base).obj V)).left ⟶
          U ⨯ (opensToSmallEtale B S hS).obj V) ≫ prod.snd
      = homOfRangeLe B S hS V (range_le_of_le_preimage B S hS U V _ le_rfl) := by
  have h := ((Over.forgetAdjStar U).homEquiv
      ((objToSmallEtaleOver B S hS U).obj ((Opens.map (objHom B S hS U).base).obj V))
      ((opensToSmallEtale B S hS).obj V)).symm_apply_apply
    (homOfRangeLe B S hS V (range_le_of_le_preimage B S hS U V _ le_rfl))
  simp only [Adjunction.homEquiv_counit] at h
  refine Eq.trans ?_ h
  exact congrArg
    (fun k : U ⨯ (opensToSmallEtale B S hS).obj V ⟶ (opensToSmallEtale B S hS).obj V ↦
      ((objStarIso B S hS U).hom.app V).left ≫ k)
    (Over.forgetAdjStar_counit_app U ((opensToSmallEtale B S hS).obj V)).symm

/-! ### The localization at `U` -/

/-- The functor `V ↦ U ⨯ V` from the opens of `S` to the localization at `U` is continuous. -/
instance isContinuous_opensToSmallEtaleStarObj :
    (opensToSmallEtale B S hS ⋙ Over.star U).IsContinuous
      (Opens.grothendieckTopology ↥S) ((topology B S hS).over U) :=
  Functor.isContinuous_comp _ _ _ (topology B S hS) _

/-- The functor `V ↦ f⁻¹(V)` from the opens of `S` to the localization at `U` is continuous. -/
instance isContinuous_mapObjToSmallEtaleOver :
    (Opens.map (objHom B S hS U).base ⋙ objToSmallEtaleOver B S hS U).IsContinuous
      (Opens.grothendieckTopology ↥S) ((topology B S hS).over U) :=
  Functor.isContinuous_comp _ _ _
    (Opens.grothendieckTopology ↥(objScheme B S hS U)) _

/-- The comparison of the structure sheaves of the small Zariski site of the scheme of `U` and
the localization at `U`. -/
noncomputable abbrev objSliceStructureMap :
    (objScheme B S hS U).ringCatSheaf ⟶
      ((objToSmallEtaleOver B S hS U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(objScheme B S hS U))
        ((topology B S hS).over U)).obj ((structureSheaf B S hS).over U) :=
  structureMap B (objScheme B S hS U) (contains_objScheme B S hS U)

/-- The map of structure sheaves given by the projection `U ⨯ V ⟶ V` and the isomorphism
`f⁻¹(V) ≅ U ⨯ V` is that of the morphism `f⁻¹(V) ⟶ V` over `S`. -/
private theorem structureSheaf_map_snd_comp_map_objStarIso (V : S.Opens) :
    (structureSheaf B S hS).obj.map
        (prod.snd : U ⨯ (opensToSmallEtale B S hS).obj V ⟶ (opensToSmallEtale B S hS).obj V).op ≫
      (structureSheaf B S hS).obj.map
        ((((objStarIso B S hS U).hom.app V).left :
          ((objToSmallEtaleOver B S hS U).obj
            ((Opens.map (objHom B S hS U).base).obj V)).left ⟶
            U ⨯ (opensToSmallEtale B S hS).obj V)).op
      = (structureSheaf B S hS).obj.map
        (homOfRangeLe B S hS V (range_le_of_le_preimage B S hS U V _ le_rfl)).op :=
  ((structureSheaf B S hS).obj.map_comp _ _).symm.trans
    (congrArg (fun k : ((objToSmallEtaleOver B S hS U).obj
          ((Opens.map (objHom B S hS U).base).obj V)).left ⟶ (opensToSmallEtale B S hS).obj V ↦
      (structureSheaf B S hS).obj.map k.op)
      (objStarIso_hom_app_left_comp_snd B S hS U V))

/-- The two composite maps of structure sheaves from the small Zariski site of `S` to the
localization at `U` agree under the isomorphism `f⁻¹(V) ≅ U ⨯ V`. -/
theorem comparisonComp_objStarIso :
    SheafOfModules.comparisonComp (structureMap B S hS) (SheafOfModules.pushforwardOver U) ≫
        (Functor.sheafPushforwardContinuousNatTrans (objStarIso B S hS U).hom RingCat.{u}
          (Opens.grothendieckTopology ↥S) ((topology B S hS).over U)).app
          ((structureSheaf B S hS).over U) =
      SheafOfModules.comparisonComp (objHom B S hS U).toRingCatSheafHom
        (objSliceStructureMap B S hS U) := by
  ext : 2
  funext V
  change (structureMap B S hS).hom.app V ≫
      (structureSheaf B S hS).obj.map
        (prod.snd : U ⨯ (opensToSmallEtale B S hS).obj V.unop ⟶
          (opensToSmallEtale B S hS).obj V.unop).op ≫
      (structureSheaf B S hS).obj.map
        ((((objStarIso B S hS U).hom.app V.unop).left :
          ((objToSmallEtaleOver B S hS U).obj
            ((Opens.map (objHom B S hS U).base).obj V.unop)).left ⟶
            U ⨯ (opensToSmallEtale B S hS).obj V.unop)).op =
    ((objHom B S hS U).toRingCatSheafHom).hom.app V ≫
      (objSliceStructureMap B S hS U).hom.app
        (Opposite.op ((Opens.map (objHom B S hS U).base).obj V.unop))
  refine Eq.trans (congrArg (fun k ↦ (structureMap B S hS).hom.app V ≫ k)
    (structureSheaf_map_snd_comp_map_objStarIso B S hS U V.unop)) ?_
  let r := homOfRangeLe B S hS V.unop (range_le_of_le_preimage B S hS U V.unop _ le_rfl)
  have key := Scheme.Opens.topIso_inv_appTop_of_comp (objHom B S hS U) V.unop
    r.hom.left.hom
    ((BigEtaleOver.hom_hom_eq B S hS r.hom).symm.trans
      (objToSmallEtaleOver_obj_left_obj_hom_hom B S hS U _))
  change (forget₂ CommRingCat RingCat.{u}).map (Scheme.Opens.topIso (X := S) V.unop).inv ≫
      (forget₂ CommRingCat RingCat.{u}).map r.hom.left.hom.appTop =
    (forget₂ CommRingCat RingCat.{u}).map ((objHom B S hS U).app V.unop) ≫
      (forget₂ CommRingCat RingCat.{u}).map
        (Scheme.Opens.topIso (X := objScheme B S hS U)
          ((Opens.map (objHom B S hS U).base).obj V.unop)).inv
  exact ((forget₂ CommRingCat RingCat.{u}).map_comp _ _).symm.trans
    ((congrArg (forget₂ CommRingCat RingCat.{u}).map key).trans
      ((forget₂ CommRingCat RingCat.{u}).map_comp _ _))

/-- The pushforward of presheaves of modules from the localization at `U` to the opens of the
scheme of `U` has a left adjoint. -/
instance presheafPushforward_objSliceStructureMap_isRightAdjoint :
    (PresheafOfModules.pushforward.{u} (objSliceStructureMap B S hS U).hom).IsRightAdjoint :=
  DCAG.ModulePullback.isRightAdjoint_pushforward _

/-- The pushforward of sheaves of modules from the localization at `U` to the opens of the scheme
of `U` has a left adjoint. -/
instance sheafPushforward_objSliceStructureMap_isRightAdjoint :
    (SheafOfModules.pushforward.{u} (objSliceStructureMap B S hS U)).IsRightAdjoint :=
  (SheafOfModules.PullbackConstruction.adjunction.{u}
    (objSliceStructureMap B S hS U)).isRightAdjoint

/-- The pullback of `f^*𝓕` from the small Zariski site of the scheme of `U` to the localization
at `U` is the restriction of the associated module `𝓕^a`, naturally in the `𝒪_S`-module `𝓕`. -/
noncomputable def associatedModuleObjIso :
    Scheme.Modules.pullback (objHom B S hS U) ⋙
        SheafOfModules.pullback.{u} (objSliceStructureMap B S hS U) ≅
      SheafOfModules.pullback.{u} (structureMap B S hS) ⋙
        SheafOfModules.overFunctor.{u} (structureSheaf B S hS) U :=
  haveI : (SheafOfModules.pushforward.{u} (objHom B S hS U).toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward (objHom B S hS U)).IsRightAdjoint
  SheafOfModules.pullbackSquareIso.{u} (objHom B S hS U).toRingCatSheafHom
      (objSliceStructureMap B S hS U) (structureMap B S hS)
      (SheafOfModules.pushforwardOver U) (objStarIso B S hS U)
      (comparisonComp_objStarIso B S hS U) ≪≫
    Functor.isoWhiskerLeft _ (SheafOfModules.pullbackPushforwardOverIso.{u} U)

/-! ### The small étale site of the scheme of `U` -/

/-- The comparison of structure sheaves for the localization at `U` is that of the small étale
site of the scheme of `U`. -/
theorem objSliceStructureMap_comparisonComp :
    SheafOfModules.comparisonComp
        (structureMap B (objScheme B S hS U) (contains_objScheme B S hS U))
        (𝟙 (DCAG.SheafOfModules.reindexRing
          (topology B (objScheme B S hS U) (contains_objScheme B S hS U))
          (localizationEquivalence B S hS U) ((structureSheaf B S hS).over U)))
      = objSliceStructureMap B S hS U :=
  (congrArg
    (fun k ↦ structureMap B (objScheme B S hS U) (contains_objScheme B S hS U) ≫ k)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The restriction of modules from the localization at `U` to the small étale site of the scheme
of `U` and then to its opens is the pushforward along `objSliceStructureMap`. -/
noncomputable def pushforwardObjSliceCompIso :
    objRestrictFunctor B S hS U ⋙
        restrictModule B (objScheme B S hS U) (contains_objScheme B S hS U) ≅
      SheafOfModules.pushforward.{u} (objSliceStructureMap B S hS U) :=
  SheafOfModules.pushforwardComp.{u}
      (structureMap B (objScheme B S hS U) (contains_objScheme B S hS U))
      (𝟙 (DCAG.SheafOfModules.reindexRing
        (topology B (objScheme B S hS U) (contains_objScheme B S hS U))
        (localizationEquivalence B S hS U) ((structureSheaf B S hS).over U))) ≪≫
    SheafOfModules.pushforwardCongr.{u} (objSliceStructureMap_comparisonComp B S hS U)

/-- The restriction of modules from the small étale site of the scheme of `U` to its opens,
through the localization at `U`. -/
noncomputable def rightAdjointObjSliceIso :
    (objRestrictEquivalence B S hS U).inverse ⋙
        SheafOfModules.pushforward.{u} (objSliceStructureMap B S hS U) ≅
      restrictModule B (objScheme B S hS U) (contains_objScheme B S hS U) :=
  Functor.isoWhiskerLeft _ (pushforwardObjSliceCompIso B S hS U).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (objRestrictEquivalence B S hS U).counitIso _ ≪≫
    Functor.leftUnitor _

/-- The associated module functor of the small étale site of the scheme of `U`, through the
localization at `U`. -/
noncomputable def associatedModuleObjSliceIso :
    SheafOfModules.pullback.{u} (objSliceStructureMap B S hS U) ⋙ objRestrictFunctor B S hS U ≅
      associatedModule B (objScheme B S hS U) (contains_objScheme B S hS U) :=
  Adjunction.leftAdjointUniq
    (((SheafOfModules.pullbackPushforwardAdjunction.{u} (objSliceStructureMap B S hS U)).comp
        (objRestrictEquivalence B S hS U).toAdjunction).ofNatIsoRight
      (rightAdjointObjSliceIso B S hS U))
    (associatedModuleAdjunction B (objScheme B S hS U) (contains_objScheme B S hS U))

/-- The associated module `(f^*𝓕)^a` on the small étale site of the scheme of `U` is the
restriction of `𝓕^a`, naturally in the `𝒪_S`-module `𝓕`. -/
noncomputable def associatedModuleObjRestrictIso :
    Scheme.Modules.pullback (objHom B S hS U) ⋙
        associatedModule B (objScheme B S hS U) (contains_objScheme B S hS U) ≅
      associatedModule B S hS ⋙ objRestrict B S hS U :=
  Functor.isoWhiskerLeft _ (associatedModuleObjSliceIso B S hS U).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (associatedModuleObjIso B S hS U) (objRestrictFunctor B S hS U) ≪≫
    Functor.associator _ _ _

/-- The isomorphism `associatedModuleObjRestrictIso` at an `𝒪_S`-module. -/
noncomputable def associatedModuleObjRestrictObjIso (𝓕 : S.Modules) :
    (associatedModule B (objScheme B S hS U) (contains_objScheme B S hS U)).obj
        ((Scheme.Modules.pullback (objHom B S hS U)).obj 𝓕) ≅
      (objRestrict B S hS U).obj ((associatedModule B S hS).obj 𝓕) :=
  (associatedModuleObjRestrictIso B S hS U).app 𝓕

end AlgebraicGeometry.SmallEtale

end
