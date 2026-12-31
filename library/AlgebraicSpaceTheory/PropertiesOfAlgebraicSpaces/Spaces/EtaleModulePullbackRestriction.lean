/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleInverseImageStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleRestrictionRingSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpUnit
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModulesOfIsoStructureMap
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackLowerShriek

/-!
# The pullback of modules along an étale morphism is restriction

## Main definitions

* `DCAG.Sheaves.RingedPoint.sheafRestrictScalarsComp₃IsoId`: restriction of scalars along `x`, `y`
  and `z` with `z ≫ y ≫ x = 𝟙` is isomorphic to the identity.
* `AlgebraicGeometry.Space.etaleInverseImageRestrictionRingMap`: the homomorphism from the inverse
  image of `𝒪_Y` to its restriction.
* `AlgebraicGeometry.Space.etaleModuleInverseImageIsoRestrictionTransport`: the inverse image of
  modules is the transport along restriction, with scalars restricted to `f⁻¹𝒪_Y`.
* `AlgebraicGeometry.Space.etaleRestrictionModuleTransportIso`: the transport of modules along
  restriction, over `𝒪_X`, is the restriction of modules.
* `AlgebraicGeometry.Space.etaleModuleInverseImageIsoEtaleModulePullback`: the inverse image of
  modules along an étale morphism is their restriction.
* `AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback`: the pullback of modules along an
  étale morphism is their restriction.

## Main results

* `AlgebraicGeometry.Space.forgetRing_fSharpInverseImage_eq_inverseImageIso`: on sheaves of sets,
  `f⁻¹𝒪_Y ⟶ 𝒪_X` is the isomorphism of inverse image and restriction.
* `AlgebraicGeometry.Space.etaleInverseImageRestrictionRingMap_comp`: the isomorphisms of `f⁻¹𝒪_Y`
  and of `𝒪_Y|_X` with `𝒪_X` are compatible.
* `AlgebraicGeometry.Space.etaleRestrictionModuleTransportIso_val_app`: the isomorphism
  `etaleRestrictionModuleTransportIso` is the identity on sections.
* `AlgebraicGeometry.Space.etaleModuleInverseImageIsoEtaleModulePullback_val_app`: on sections,
  `etaleModuleInverseImageIsoEtaleModulePullback` is
  `etaleModuleInverseImageIsoRestrictionTransport`.
* `AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback_unit_app`: the isomorphism
  `modulePullbackIsoEtaleModulePullback` is compatible with the units of the adjunctions.

## References

* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.RingedPoint

universe w vv uu

variable {T : Type uu} [Category.{vv} T] {J : GrothendieckTopology T}
  {O P Q : Sheaf J RingCat.{w}}

/-- Restriction of scalars along `x`, `y` and `z` with `z ≫ y ≫ x = 𝟙` is isomorphic to the
identity. -/
noncomputable def sheafRestrictScalarsComp₃IsoId (x : P ⟶ Q) (y : O ⟶ P) (z : Q ⟶ O)
    (h : z ≫ (y ≫ x) = 𝟙 Q) :
    SheafOfModules.restrictScalars.{w} x ⋙ (SheafOfModules.restrictScalars.{w} y ⋙
        SheafOfModules.restrictScalars.{w} z) ≅ 𝟭 (SheafOfModules.{w} Q) :=
  sheafRestrictScalarsCompIsoId (y ≫ x) z h

end DCAG.Sheaves.RingedPoint

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

include hf

/-! ### The ring-sheaf triangle -/

/-- On sheaves of sets, `f⁻¹𝒪_Y ⟶ 𝒪_X` is the isomorphism of inverse image and restriction. -/
theorem forgetRing_fSharpInverseImage_eq_inverseImageIso :
    (smallEtaleRingedTopos B S hS X).forgetRing.map
        (smallEtaleRingedToposHom B S hS f).fSharpInverseImage =
      (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
        (structureSetSheaf B S hS Y) := by
  have key := AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv
    (smallEtaleRingedToposHom B S hS f)
  have e : ((smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv
        ((smallEtaleRingedTopos B S hS Y).forgetRing.obj (smallEtaleRingedTopos B S hS Y).O)
        ((smallEtaleRingedTopos B S hS X).forgetRing.obj
          (smallEtaleRingedTopos B S hS X).O)).symm
      ((smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app
        (structureSetSheaf B S hS Y)) =
        (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
          (structureSetSheaf B S hS Y) :=
    (Equiv.symm_apply_eq _).mpr
      (Adjunction.homEquiv_leftAdjointUniq_hom_app
        (smallToposMorphismTypeU B S hS f).adj
        (smallEtaleSetRestrictionAdjunction B S hS f hf)
        (structureSetSheaf B S hS Y)).symm
  rw [key, forgetRing_map_fSharp, structureSharpSet_eq_unit B S hS f hf, e]

/-- The homomorphism from the inverse image of `𝒪_Y` to its restriction. -/
noncomputable def etaleInverseImageRestrictionRingMap :
    inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
        (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS Y) ⟶
      pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
        (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y) :=
  pullbackRingSheafMapOfNatTrans.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
    (structureRingSheaf B S hS Y) (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom

/-- The isomorphisms of `f⁻¹𝒪_Y` and of `𝒪_Y|_X` with `𝒪_X` are compatible. -/
theorem etaleInverseImageRestrictionRingMap_comp :
    etaleInverseImageRestrictionRingMap B S hS f hf ≫
        (etaleRestrictionRingSheafIso B S hS f hf).hom =
      (etaleStructureRingSheafIso B S hS f hf).hom := by
  let G := sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})
  let Φ := smallEtaleRingedToposHom B S hS f
  have hid : G.map (etaleRestrictionRingSheafIso B S hS f hf).hom = 𝟙 (G.obj
      (pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
        (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y))) :=
    restrictionRingIso_hom_ringSheafMap (SmallEtale.topology B S hS X.1)
      (SmallEtale.topology B S hS Y.1) (smallEtalePostcomp B S hS f hf)
      (structureRingSheaf B S hS Y)
  have h : G.map (etaleStructureRingSheafIso B S hS f hf).hom =
      G.map (etaleInverseImageRestrictionRingMap B S hS f hf) :=
    (congrArg (fun m ↦ G.map m) (RingedToposHom.forgetCommRingSheaf_map_fSharpInverseImage Φ)).trans
      ((RingedToposHom.forgetRing_map_fSharpInverseImage Φ).symm.trans
        ((forgetRing_fSharpInverseImage_eq_inverseImageIso B S hS f hf).trans
          (ringSheafMap_pullbackRingSheafMapOfNatTrans.{u, u, u, u + 1, u, u + 1}
            (SmallEtale.topology B S hS X.1) (structureRingSheaf B S hS Y)
            (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom).symm))
  exact G.map_injective ((G.map_comp _ _).trans ((congrArg
    (fun q ↦ G.map (etaleInverseImageRestrictionRingMap B S hS f hf) ≫ q) hid).trans
      ((Category.comp_id _).trans h.symm)))

/-! ### Transport of the modules -/

/-- The inverse image of modules is the transport along restriction, with scalars restricted to
`f⁻¹𝒪_Y`. -/
noncomputable def etaleModuleInverseImageIsoRestrictionTransport :
    inverseImageModules.{u, u, u, u + 1, u, u + 1}
        (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS Y) ≅
      pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
          (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y) ⋙
        SheafOfModules.restrictScalars (etaleInverseImageRestrictionRingMap B S hS f hf) :=
  pullbackModuleFunctorIsoOfNatIso.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
    (structureRingSheaf B S hS Y) (smallToposMorphismTypeUInverseImageIso B S hS f hf)
    (etaleInverseImageRestrictionRingMap B S hS f hf)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans.{u, u, u, u + 1, u, u + 1}
      (SmallEtale.topology B S hS X.1) (structureRingSheaf B S hS Y)
      (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom)

/-- The transport of modules along restriction, over `𝒪_X`, is the restriction of modules. -/
noncomputable def etaleRestrictionModuleTransportIso :
    (pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
            (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y) ⋙
          SheafOfModules.restrictScalars (etaleInverseImageRestrictionRingMap B S hS f hf)) ⋙
        SheafOfModules.restrictScalars (etaleStructureRingSheafIso B S hS f hf).inv ≅
      etaleModulePullback.{u, u} B S hS f hf :=
  let i := etaleStructureRingSheafIso B S hS f hf
  let r := (etaleRestrictionRingSheafIso B S hS f hf).hom
  let b := etaleInverseImageRestrictionRingMap B S hS f hf
  let A := pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
    (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y)
  let P : Modules.{u, u} B S hS Y.1 Y.2 ⥤ SheafOfModules.{u} A :=
    pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
      (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y)
  let T : SheafOfModules.{u} A ⥤ Modules.{u, u} B S hS X.1 X.2 :=
    SheafOfModules.restrictScalars b ⋙ SheafOfModules.restrictScalars i.inv
  let Q : Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} A := SheafOfModules.restrictScalars r
  let E : Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 :=
    etaleModulePullback.{u, u} B S hS f hf
  let e : P ≅ E ⋙ Q :=
    restrictionModuleIso (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)
      (smallEtalePostcomp B S hS f hf) (structureRingSheaf B S hS Y)
  Functor.associator P (SheafOfModules.restrictScalars b) (SheafOfModules.restrictScalars i.inv) ≪≫
    Functor.isoWhiskerRight e T ≪≫ Functor.associator E Q T ≪≫
    Functor.isoWhiskerLeft E
      (DCAG.Sheaves.RingedPoint.sheafRestrictScalarsComp₃IsoId r b i.inv
        ((congrArg (fun q ↦ i.inv ≫ q)
          (etaleInverseImageRestrictionRingMap_comp B S hS f hf)).trans i.inv_hom_id)) ≪≫
    E.rightUnitor

/-- The isomorphism `etaleRestrictionModuleTransportIso` is the identity on sections. -/
theorem etaleRestrictionModuleTransportIso_val_app (G : Modules.{u, u} B S hS Y.1 Y.2)
    (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (n : ((pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS X.1)
      (smallEtaleSetRestriction B S hS f hf) (structureRingSheaf B S hS Y)).obj G).val.obj U) :
    ((etaleRestrictionModuleTransportIso B S hS f hf).hom.app G).val.app U n = n :=
  rfl

/-! ### The pullback of modules along an étale morphism is étale restriction -/

/-- The inverse image of modules along an étale morphism is their restriction. -/
@[stacks 03LW "the inverse image of modules is étale restriction"]
noncomputable def etaleModuleInverseImageIsoEtaleModulePullback :
    etaleModuleInverseImage B S hS f hf ≅ etaleModulePullback.{u, u} B S hS f hf :=
  Functor.isoWhiskerRight (etaleModuleInverseImageIsoRestrictionTransport B S hS f hf)
      (SheafOfModules.restrictScalars (etaleStructureRingSheafIso B S hS f hf).inv) ≪≫
    etaleRestrictionModuleTransportIso B S hS f hf

/-- On sections, `etaleModuleInverseImageIsoEtaleModulePullback` is
`etaleModuleInverseImageIsoRestrictionTransport`. -/
theorem etaleModuleInverseImageIsoEtaleModulePullback_val_app
    (G : Modules.{u, u} B S hS Y.1 Y.2) (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (m : ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS Y)).obj G).val.obj U) :
    ((etaleModuleInverseImageIsoEtaleModulePullback B S hS f hf).hom.app G).val.app U m =
      ((etaleModuleInverseImageIsoRestrictionTransport B S hS f hf).hom.app G).val.app U m :=
  etaleRestrictionModuleTransportIso_val_app B S hS f hf G U _

/-- The pullback of modules along an étale morphism is their restriction. -/
@[stacks 03LW "pullback of modules along an étale morphism is étale restriction",
  stacks 03LV "the identification f^*G = G|_{X_étale}"]
noncomputable def modulePullbackIsoEtaleModulePullback :
    modulePullback B S hS f ≅ etaleModulePullback.{u, u} B S hS f hf :=
  modulePullbackIsoEtaleModuleInverseImage B S hS f hf ≪≫
    etaleModuleInverseImageIsoEtaleModulePullback B S hS f hf

/-- The isomorphism `modulePullbackIsoEtaleModulePullback` is compatible with the units of the
adjunctions. -/
@[stacks 03LW "canonical module comparison"]
theorem modulePullbackIsoEtaleModulePullback_unit_app (G : Modules.{u, u} B S hS Y.1 Y.2)
    (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (m : ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS Y)).obj G).val.obj U) :
    ((extendScalarsFSharpAdjunction B S hS f).unit.app
          ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
            (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS Y)).obj G) ≫
        (SheafOfModules.restrictScalars
          (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage).map
            ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app G)).val.app U m =
      ((etaleModuleInverseImageIsoRestrictionTransport B S hS f hf).hom.app G).val.app U m :=
  (congrArg (fun x ↦ ((etaleModuleInverseImageIsoEtaleModulePullback B S hS f hf).hom.app
        G).val.app U x)
      (modulePullbackIsoEtaleModuleInverseImage_unit_app B S hS f hf G U m)).trans
    (etaleModuleInverseImageIsoEtaleModulePullback_val_app B S hS f hf G U m)

end AlgebraicGeometry.Space

end
