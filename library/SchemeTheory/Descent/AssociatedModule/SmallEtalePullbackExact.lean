/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePullbackExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackExactFromExtendScalars
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsCompIso
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFaithfullyFlatInverseImage
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleInverseImageReflectsZero
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSiteHomGeneral
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleToposRingedHom

/-!
# The pullback along `S_étale ⟶ S_Zar` is exact and reflects zero

Let `S` be a scheme and `ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)` the morphism of ringed topoi. The pullback
`ε^*` of sheaves of modules is exact, and `ε^*𝓕 = 0` implies `𝓕 = 0`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.toZariskiModulePullback`: the functor `ε^*` on sheaves of modules.
* `AlgebraicGeometry.SmallEtale.imageSectionsToInverseImageCommRing`: the comparison of the presheaf
  `V ↦ 𝒪_S(im V)` with `ε⁻¹𝒪_S`.

## Main results

* `AlgebraicGeometry.SmallEtale.exactFunctor_pullbackModules_toZariski`: the functor `ε^*` is exact.
* `AlgebraicGeometry.SmallEtale.isZero_of_isZero_toZariskiModulePullback`: a sheaf of modules `𝓕`
  with `ε^*𝓕 = 0` is zero.

## References

* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
* [Stacks Project, Tag 0GNA](https://stacks.math.columbia.edu/tag/0GNA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The pullback `ε^*` of sheaves of modules along the morphism of ringed topoi
`ε : S_étale ⟶ S_Zar`. Its categories are written out, so that the universes of the two sites are
found by unification. -/
noncomputable abbrev toZariskiModulePullback :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (ringedTopos B S hS).O) :=
  (toZariskiAbstractRingedToposHom B S hS).toRingedToposModulesHom.pullbackModules

/-- The map `ε⁻¹𝒪_S ⟶ 𝒪` of `ε` is `inverseImageStructureMap`, up to the comparison of the two
inverse images. -/
private theorem fSharpInverseImage_hom_eq_comp :
    (toZariskiAbstractRingedToposHom B S hS).fSharpInverseImage.hom =
      ((invCommRingIso B S hS).hom.app S.zariskiCommRingSheaf).hom ≫
        (inverseImageStructureMap B S hS).hom :=
  congrArg (·.hom) (toZariskiAbstractRingedToposHom_fSharpInverseImage B S hS)

/-- The pullback `ε^*` of sheaves of modules along `ε : S_étale ⟶ S_Zar` is exact. -/
@[stacks 08H8 "exactness"]
theorem exactFunctor_pullbackModules_toZariski :
    exactFunctor
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O))
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (ringedTopos B S hS).O))
      (toZariskiModulePullback B S hS) := by
  refine exactFunctor_pullbackModules_of_preservesFiniteLimits
    (toZariskiAbstractRingedToposHom B S hS) ?_
  have h₂ := extendScalars_preservesFiniteLimits (topology B S hS)
    (inverseImageStructureMap B S hS) (isFlatMapULift_inverseImageStructureMap B S hS)
  rw [fSharpInverseImage_hom_eq_comp B S hS]
  exact preservesFiniteLimits_extendScalars_comp_iso (topology B S hS)
    ((invCommRingIso B S hS).hom.app S.zariskiCommRingSheaf).hom
    (inverseImageStructureMap B S hS).hom _ _ _
    ((sheafCompose (topology B S hS) (forget₂ CommRingCat.{u} RingCat.{u})).mapIso
      ((invCommRingIso B S hS).app S.zariskiCommRingSheaf)) rfl h₂

/-! ### The pullback reflects zero -/

/-- The comparison of the two constructions of the inverse image `ε⁻¹𝒪_S`: the one along the
morphism of topoi and the pullback of sheaves of commutative rings. -/
noncomputable abbrev invCommRingIsoStructure :
    (inverseImageCommRingFunctor.{u, u, u, u + 1, u, u} (toposHom B S hS)).obj
        S.zariskiCommRingSheaf ≅
      (inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf :=
  (invCommRingIso B S hS).app S.zariskiCommRingSheaf

/-- The comparison `invCommRingIsoStructure` on the underlying sheaves of rings. -/
noncomputable abbrev invCommRingIsoStructureRing :
    (sheafCompose (topology B S hS) (forget₂ CommRingCat.{u} RingCat.{u})).obj
        ((inverseImageCommRingFunctor.{u, u, u, u + 1, u, u} (toposHom B S hS)).obj
          S.zariskiCommRingSheaf) ≅
      (sheafCompose (topology B S hS) (forget₂ CommRingCat.{u} RingCat.{u})).obj
        ((inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf) :=
  (sheafCompose (topology B S hS) (forget₂ CommRingCat.{u} RingCat.{u})).mapIso
    (invCommRingIsoStructure B S hS)

/-- The inverse of `invCommRingIsoStructureRing` is an isomorphism of presheaves of rings. -/
instance isIso_invCommRingIsoStructureRing_inv_hom :
    IsIso ((invCommRingIsoStructureRing B S hS).inv.hom) :=
  inferInstanceAs (IsIso ((sheafToPresheaf (topology B S hS) RingCat.{u}).mapIso
    (invCommRingIsoStructureRing B S hS)).inv)

/-- The comparison of the presheaf `V ↦ 𝒪_S(im V)` on the small étale site with the inverse image
`ε⁻¹𝒪_S` along the morphism of topoi. -/
noncomputable def imageSectionsToInverseImageCommRing :
    imageSectionsPresheaf B S hS ⟶
      ((inverseImageCommRingFunctor.{u, u, u, u + 1, u, u} (toposHom B S hS)).obj
        S.zariskiCommRingSheaf).obj :=
  imageSectionsToInverseImage B S hS ≫ (invCommRingIsoStructure B S hS).inv.hom

/-- The comparison `imageSectionsToInverseImageCommRing` is locally injective. -/
instance isLocallyInjective_imageSectionsToInverseImageCommRing :
    Presheaf.IsLocallyInjective (topology B S hS)
      (Functor.whiskerRight (imageSectionsToInverseImageCommRing B S hS)
        (forget₂ CommRingCat.{u} RingCat.{u})) :=
  inferInstanceAs (Presheaf.IsLocallyInjective (topology B S hS)
    (imageSectionsToInverseImageRing B S hS ≫ (invCommRingIsoStructureRing B S hS).inv.hom))

/-- The comparison `imageSectionsToInverseImageCommRing` is locally surjective. -/
instance isLocallySurjective_imageSectionsToInverseImageCommRing :
    Presheaf.IsLocallySurjective (topology B S hS)
      (Functor.whiskerRight (imageSectionsToInverseImageCommRing B S hS)
        (forget₂ CommRingCat.{u} RingCat.{u})) :=
  inferInstanceAs (Presheaf.IsLocallySurjective (topology B S hS)
    (imageSectionsToInverseImageRing B S hS ≫ (invCommRingIsoStructureRing B S hS).inv.hom))

/-- The composite of `imageSectionsToInverseImageCommRing` with the map `ε⁻¹𝒪_S ⟶ 𝒪` is the
restriction `𝒪_S(im V) ⟶ Γ(V, 𝒪_V)`. -/
theorem imageSectionsToInverseImageCommRing_comp_fSharpCommRing :
    imageSectionsToInverseImageCommRing B S hS ≫
        fSharpCommRing (toZariskiAbstractRingedToposHom B S hS).toRingedToposModulesHom
      = imageSectionsRestriction B S hS := by
  have hθ : fSharpCommRing (toZariskiAbstractRingedToposHom B S hS).toRingedToposModulesHom
      = (invCommRingIsoStructure B S hS).hom.hom ≫ (inverseImageStructureMap B S hS).hom :=
    fSharpInverseImage_hom_eq_comp B S hS
  have hid : (invCommRingIsoStructure B S hS).inv.hom ≫
      (invCommRingIsoStructure B S hS).hom.hom = 𝟙 _ :=
    congrArg (fun m : (inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf ⟶
        (inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf ↦ m.hom)
      (invCommRingIsoStructure B S hS).inv_hom_id
  rw [hθ]
  change imageSectionsToInverseImage B S hS ≫ (invCommRingIsoStructure B S hS).inv.hom ≫
    ((invCommRingIsoStructure B S hS).hom.hom ≫ (inverseImageStructureMap B S hS).hom) = _
  rw [← Category.assoc ((invCommRingIsoStructure B S hS).inv.hom), hid, Category.id_comp]
  exact imageSectionsToInverseImage_comp_inverseImageStructureMap B S hS

/-- A sheaf of `𝒪_S`-modules `𝓕` with `ε^*𝓕 = 0` is zero. -/
@[stacks 08H8 "the pullback detects 0"]
theorem isZero_of_isZero_toZariskiModulePullback
    (𝓕 : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O))
    (h : IsZero ((toZariskiModulePullback B S hS).obj 𝓕)) : IsZero 𝓕 := by
  refine isZero_of_isZero_inverseImageModules B S hS 𝓕 ?_
  have hσ : LocallyFaithfullyFlat (topology B S hS)
      (imageSectionsToInverseImageCommRing B S hS ≫
        fSharpCommRing (toZariskiAbstractRingedToposHom B S hS).toRingedToposModulesHom) := by
    rw [imageSectionsToInverseImageCommRing_comp_fSharpCommRing]
    exact locallyFaithfullyFlat_imageSectionsRestriction B S hS
  exact @isZero_of_isZero_extendScalars_obj_of_locallyFaithfullyFlat_comp
    (SmallEtale B S hS) _ (topology B S hS) _ _
    (fSharpCommRing (toZariskiAbstractRingedToposHom B S hS).toRingedToposModulesHom)
    _ (imageSectionsToInverseImageCommRing B S hS)
    (inverseImageRingSheaf (toposHom B S hS)
      (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf (ringedTopos B S hS).O).property
    _ _ (isLocallyInjective_imageSectionsToInverseImageCommRing B S hS)
    (isLocallySurjective_imageSectionsToInverseImageCommRing B S hS)
    hσ ((toZariskiModuleInverseImage B S hS).obj 𝓕) h

end AlgebraicGeometry.SmallEtale

end
