/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackModuleRestrictionSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleRestrictScalarsNatIso

/-!
# Transport of sheaves of modules across a square of functors
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor Opposite CategoryTheory.Sheaf

namespace DCAG.Sheaves.ToposPullback

open DCAG.Sheaves.RingedPoint DCAG.Sheaves.RingedToposModules

universe w vX uX vY uY vX' uX' vY' uY'

section Restriction

variable {C : Type uY} [Category.{vY} C] {D : Type uX} [Category.{vX} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K RingCat.{w})

/-- The restriction of modules along a functor of sites is the transport along the restriction of
sheaves. -/
noncomputable def restrictionModulesIso :
    restrictionModules J K G O ≅
      pullbackModuleFunctor J (G.sheafPushforwardContinuous (Type w) J K) O ⋙
        SheafOfModules.restrictScalars (restrictionRingIso J K G O).inv :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (sheafRestrictScalarsCompIsoId (restrictionRingIso J K G O).hom
      (restrictionRingIso J K G O).inv (restrictionRingIso J K G O).inv_hom_id).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictionModuleIso J K G O).symm _

omit [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Restriction of scalars commutes with restriction of modules. -/
theorem restrictScalars_comp_restrictionModules {O₁ : Sheaf K RingCat.{w}} (a : O₁ ⟶ O) :
    SheafOfModules.restrictScalars a ⋙ restrictionModules J K G O₁ =
      restrictionModules J K G O ⋙
        SheafOfModules.restrictScalars ((G.sheafPushforwardContinuous RingCat.{w} J K).map a) :=
  rfl

end Restriction

section Square

variable {CX : Type uX} [Category.{vX} CX] {CY : Type uY} [Category.{vY} CY]
  {CX' : Type uX'} [Category.{vX'} CX'] {CY' : Type uY'} [Category.{vY'} CY']
  (JX : GrothendieckTopology CX) (JY : GrothendieckTopology CY)
  (JX' : GrothendieckTopology CX') (JY' : GrothendieckTopology CY')
  [JX.HasSheafCompose (forget RingCat.{w})] [JY.HasSheafCompose (forget RingCat.{w})]
  [JX'.HasSheafCompose (forget RingCat.{w})] [JY'.HasSheafCompose (forget RingCat.{w})]
  [JX.HasSheafCompose (forget AddCommGrpCat.{w})] [JY.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JX'.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JY'.HasSheafCompose (forget AddCommGrpCat.{w})]
  (uX : CX ⥤ CX') [uX.IsContinuous JX JX'] (uY : CY ⥤ CY') [uY.IsContinuous JY JY']
  (Φ : Sheaf JX (Type w) ⥤ Sheaf JY (Type w)) [PreservesFiniteProducts Φ]
  (Φ' : Sheaf JX' (Type w) ⥤ Sheaf JY' (Type w)) [PreservesFiniteProducts Φ']
  (O' : Sheaf JX' RingCat.{w}) {R' : Sheaf JY' RingCat.{w}}

/-- The morphism of ring sheaves of the left way around the square. -/
noncomputable def squareRingMapLeft (σ' : R' ⟶ pullbackRingSheaf JY' Φ' O') :
    (uY.sheafPushforwardContinuous RingCat.{w} JY JY').obj R' ⟶
      pullbackRingSheaf JY (Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY') O' :=
  ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ' ≫
    (restrictionRingIso JY JY' uY (pullbackRingSheaf JY' Φ' O')).inv) ≫
    (pullbackRingSheafCompIso JY JY' (uY.sheafPushforwardContinuous (Type w) JY JY') Φ' O').hom

/-- The morphism of ring sheaves of the right way around the square. -/
noncomputable def squareRingMapRight
    (σ : (uY.sheafPushforwardContinuous RingCat.{w} JY JY').obj R' ⟶
      pullbackRingSheaf JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O')) :
    (uY.sheafPushforwardContinuous RingCat.{w} JY JY').obj R' ⟶
      pullbackRingSheaf JY (uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ) O' :=
  (σ ≫ pullbackRingSheafMap JY Φ (restrictionRingIso JX JX' uX O').inv) ≫
    (pullbackRingSheafCompIso JY JX Φ (uX.sheafPushforwardContinuous (Type w) JX JX') O').hom

omit [JX.HasSheafCompose (forget RingCat.{w})] [JX.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JY.HasSheafCompose (forget AddCommGrpCat.{w})] [JX'.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JY'.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- `squareRingMapLeft` is the restriction of `σ'` on the sheaves of sets. -/
theorem ringSheafMap_squareRingMapLeft (σ' : R' ⟶ pullbackRingSheaf JY' Φ' O') :
    (sheafCompose JY (forget RingCat.{w})).map (squareRingMapLeft JY JX' JY' uY Φ' O' σ') =
      (uY.sheafPushforwardContinuous (Type w) JY JY').map
        ((sheafCompose JY' (forget RingCat.{w})).map σ') :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

omit [JX.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JY.HasSheafCompose (forget AddCommGrpCat.{w})] [JX'.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JY'.HasSheafCompose (forget AddCommGrpCat.{w})] [JY'.HasSheafCompose (forget RingCat.{w})] in
/-- `squareRingMapRight` is `σ` on the sheaves of sets. -/
theorem ringSheafMap_squareRingMapRight
    (σ : (uY.sheafPushforwardContinuous RingCat.{w} JY JY').obj R' ⟶
      pullbackRingSheaf JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O')) :
    (sheafCompose JY (forget RingCat.{w})).map (squareRingMapRight JX JY JX' JY' uX uY Φ O' σ) =
      (sheafCompose JY (forget RingCat.{w})).map σ := by
  rw [squareRingMapRight, Functor.map_comp, Functor.map_comp, ringSheafMap_pullbackRingSheafMap,
    restrictionRingIso_inv_ringSheafMap]
  exact (congrArg (· ≫ _) ((congrArg (_ ≫ ·)
    (Φ.map_id ((uX.sheafPushforwardContinuous (Type w) JX JX').obj (Sheaf.ringSheaf O')))).trans
      (Category.comp_id _))).trans (Category.comp_id _)

/-- The left way around the square, as one transport. -/
noncomputable def squareLeftIso (σ' : R' ⟶ pullbackRingSheaf JY' Φ' O') :
    (pullbackModuleFunctor JY' Φ' O' ⋙ SheafOfModules.restrictScalars σ') ⋙
        restrictionModules JY JY' uY R' ≅
      pullbackModuleFunctor JY (Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY') O' ⋙
        SheafOfModules.restrictScalars (squareRingMapLeft JY JX' JY' uY Φ' O' σ') :=
  have e₁ : (pullbackModuleFunctor JY' Φ' O' ⋙ SheafOfModules.restrictScalars σ') ⋙
        restrictionModules JY JY' uY R' =
      pullbackModuleFunctor JY' Φ' O' ⋙ (restrictionModules JY JY' uY
        (pullbackRingSheaf JY' Φ' O') ⋙ SheafOfModules.restrictScalars
          ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ')) :=
    (Functor.assoc _ _ _).trans (congrArg (pullbackModuleFunctor JY' Φ' O' ⋙ ·)
      (restrictScalars_comp_restrictionModules JY JY' uY (pullbackRingSheaf JY' Φ' O') σ'))
  have e₂ : pullbackModuleFunctor JY' Φ' O' ⋙
        ((pullbackModuleFunctor JY (uY.sheafPushforwardContinuous (Type w) JY JY')
          (pullbackRingSheaf JY' Φ' O') ⋙ SheafOfModules.restrictScalars
            (restrictionRingIso JY JY' uY (pullbackRingSheaf JY' Φ' O')).inv) ⋙
          SheafOfModules.restrictScalars
            ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ')) =
      (pullbackModuleFunctor JY' Φ' O' ⋙
          pullbackModuleFunctor JY (uY.sheafPushforwardContinuous (Type w) JY JY')
            (pullbackRingSheaf JY' Φ' O')) ⋙
        SheafOfModules.restrictScalars
          ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ' ≫
            (restrictionRingIso JY JY' uY (pullbackRingSheaf JY' Φ' O')).inv) :=
    (congrArg (pullbackModuleFunctor JY' Φ' O' ⋙ ·)
      ((Functor.assoc _ _ _).trans (congrArg (pullbackModuleFunctor JY
            (uY.sheafPushforwardContinuous (Type w) JY JY') (pullbackRingSheaf JY' Φ' O') ⋙ ·)
        (RingedToposModules.restrictScalars_comp _ _)))).trans (Functor.assoc _ _ _).symm
  have e₃ : (pullbackModuleFunctor JY (Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY') O' ⋙
          SheafOfModules.restrictScalars (pullbackRingSheafCompIso JY JY'
            (uY.sheafPushforwardContinuous (Type w) JY JY') Φ' O').hom) ⋙
        SheafOfModules.restrictScalars
          ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ' ≫
            (restrictionRingIso JY JY' uY (pullbackRingSheaf JY' Φ' O')).inv) =
      pullbackModuleFunctor JY (Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY') O' ⋙
        SheafOfModules.restrictScalars (squareRingMapLeft JY JX' JY' uY Φ' O' σ') :=
    (Functor.assoc _ _ _).trans (congrArg (pullbackModuleFunctor JY
      (Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY') O' ⋙ ·)
        (RingedToposModules.restrictScalars_comp _ _))
  eqToIso e₁ ≪≫
    Functor.isoWhiskerLeft (pullbackModuleFunctor JY' Φ' O')
      (Functor.isoWhiskerRight (restrictionModulesIso JY JY' uY (pullbackRingSheaf JY' Φ' O'))
        (SheafOfModules.restrictScalars
          ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ'))) ≪≫
    eqToIso e₂ ≪≫
    Functor.isoWhiskerRight (pullbackModuleCompIso JY JY'
        (uY.sheafPushforwardContinuous (Type w) JY JY') Φ' O')
      (SheafOfModules.restrictScalars
        ((uY.sheafPushforwardContinuous RingCat.{w} JY JY').map σ' ≫
          (restrictionRingIso JY JY' uY (pullbackRingSheaf JY' Φ' O')).inv)) ≪≫
    eqToIso e₃

/-- The right way around the square, as one transport. -/
noncomputable def squareRightIso
    (σ : (uY.sheafPushforwardContinuous RingCat.{w} JY JY').obj R' ⟶
      pullbackRingSheaf JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O')) :
    restrictionModules JX JX' uX O' ⋙
        (pullbackModuleFunctor JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O') ⋙
          SheafOfModules.restrictScalars σ) ≅
      pullbackModuleFunctor JY (uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ) O' ⋙
        SheafOfModules.restrictScalars (squareRingMapRight JX JY JX' JY' uX uY Φ O' σ) :=
  have e₁ : (pullbackModuleFunctor JX (uX.sheafPushforwardContinuous (Type w) JX JX') O' ⋙
          SheafOfModules.restrictScalars (restrictionRingIso JX JX' uX O').inv) ⋙
        (pullbackModuleFunctor JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O') ⋙
          SheafOfModules.restrictScalars σ) =
      pullbackModuleFunctor JX (uX.sheafPushforwardContinuous (Type w) JX JX') O' ⋙
        ((SheafOfModules.restrictScalars (restrictionRingIso JX JX' uX O').inv ⋙
          pullbackModuleFunctor JY Φ
            ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O')) ⋙
          SheafOfModules.restrictScalars σ) := rfl
  have e₂ : pullbackModuleFunctor JX (uX.sheafPushforwardContinuous (Type w) JX JX') O' ⋙
        ((pullbackModuleFunctor JY Φ
            (pullbackRingSheaf JX (uX.sheafPushforwardContinuous (Type w) JX JX') O') ⋙
          SheafOfModules.restrictScalars
            (pullbackRingSheafMap JY Φ (restrictionRingIso JX JX' uX O').inv)) ⋙
          SheafOfModules.restrictScalars σ) =
      (pullbackModuleFunctor JX (uX.sheafPushforwardContinuous (Type w) JX JX') O' ⋙
          pullbackModuleFunctor JY Φ
            (pullbackRingSheaf JX (uX.sheafPushforwardContinuous (Type w) JX JX') O')) ⋙
        SheafOfModules.restrictScalars
          (σ ≫ pullbackRingSheafMap JY Φ (restrictionRingIso JX JX' uX O').inv) :=
    (congrArg (pullbackModuleFunctor JX (uX.sheafPushforwardContinuous (Type w) JX JX') O' ⋙ ·)
      ((Functor.assoc _ _ _).trans (congrArg (pullbackModuleFunctor JY Φ
            (pullbackRingSheaf JX (uX.sheafPushforwardContinuous (Type w) JX JX') O') ⋙ ·)
        (RingedToposModules.restrictScalars_comp _ _)))).trans (Functor.assoc _ _ _).symm
  have e₃ : (pullbackModuleFunctor JY (uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ) O' ⋙
          SheafOfModules.restrictScalars (pullbackRingSheafCompIso JY JX Φ
            (uX.sheafPushforwardContinuous (Type w) JX JX') O').hom) ⋙
        SheafOfModules.restrictScalars
          (σ ≫ pullbackRingSheafMap JY Φ (restrictionRingIso JX JX' uX O').inv) =
      pullbackModuleFunctor JY (uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ) O' ⋙
        SheafOfModules.restrictScalars (squareRingMapRight JX JY JX' JY' uX uY Φ O' σ) :=
    (Functor.assoc _ _ _).trans (congrArg (pullbackModuleFunctor JY
      (uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ) O' ⋙ ·)
        (RingedToposModules.restrictScalars_comp _ _))
  Functor.isoWhiskerRight (restrictionModulesIso JX JX' uX O') _ ≪≫
    eqToIso e₁ ≪≫
    Functor.isoWhiskerLeft
      (pullbackModuleFunctor JX (uX.sheafPushforwardContinuous (Type w) JX JX') O')
      (Functor.isoWhiskerRight (pullbackModuleFunctorRestrictScalarsIso JY Φ
        (restrictionRingIso JX JX' uX O').inv).symm (SheafOfModules.restrictScalars σ)) ≪≫
    eqToIso e₂ ≪≫
    Functor.isoWhiskerRight (pullbackModuleCompIso JY JX Φ
        (uX.sheafPushforwardContinuous (Type w) JX JX') O')
      (SheafOfModules.restrictScalars
        (σ ≫ pullbackRingSheafMap JY Φ (restrictionRingIso JX JX' uX O').inv)) ≪≫
    eqToIso e₃

/-- The two ways around a square of functors that commutes on sheaves of sets, compatibly with the
ring sheaves, agree on modules. -/
noncomputable def pullbackModuleRestrictionSquareIso
    (θ : Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY' ≅
      uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ)
    (β : pullbackRingSheaf JY (Φ' ⋙ uY.sheafPushforwardContinuous (Type w) JY JY') O' ⟶
      pullbackRingSheaf JY (uX.sheafPushforwardContinuous (Type w) JX JX' ⋙ Φ) O')
    (hβ : (sheafCompose JY (forget RingCat.{w})).map β = θ.hom.app (Sheaf.ringSheaf O'))
    (σ' : R' ⟶ pullbackRingSheaf JY' Φ' O')
    (σ : (uY.sheafPushforwardContinuous RingCat.{w} JY JY').obj R' ⟶
      pullbackRingSheaf JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O'))
    (h : squareRingMapLeft JY JX' JY' uY Φ' O' σ' ≫ β =
      squareRingMapRight JX JY JX' JY' uX uY Φ O' σ) :
    (pullbackModuleFunctor JY' Φ' O' ⋙ SheafOfModules.restrictScalars σ') ⋙
        restrictionModules JY JY' uY R' ≅
      restrictionModules JX JX' uX O' ⋙
        (pullbackModuleFunctor JY Φ ((uX.sheafPushforwardContinuous RingCat.{w} JX JX').obj O') ⋙
          SheafOfModules.restrictScalars σ) :=
  squareLeftIso JY JX' JY' uY Φ' O' σ' ≪≫
    pullbackModuleRestrictScalarsIsoOfNatIso JY O' θ β hβ _ _ h ≪≫
    (squareRightIso JX JY JX' JY' uX uY Φ O' σ).symm

end Square

end DCAG.Sheaves.ToposPullback
