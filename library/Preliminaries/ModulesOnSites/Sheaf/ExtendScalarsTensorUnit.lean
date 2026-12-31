/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtendScalarsTensorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsTensorValue

/-!
# Extension of scalars of a tensor product on sections
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.PresheafOfModules.ChangeOfRings
open DCAG.SheafOfModules.TensorSheafification

namespace DCAG.Sheaves.RingedToposModules

universe w v u

section UnitFormulas

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- `extendScalarsSheafifyIso` is the sheafification of the extension of scalars of the unit. -/
theorem extendScalarsSheafifyIso_hom_eq_map_unit
    (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (extendScalarsSheafifyIso θ h₁ h₂ P).hom =
      (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
        ((changeOfRings θ).map
          ((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₁ h₁) (𝟙 _)).unit.app P)) :=
  rfl

/-- The sheafification of `f` is `f` on sections of the presheaf. -/
private theorem unit_comp_val_eq_of_eq_map {P Q : PresheafOfModules.{w} (ringPresheaf A₂)}
    (f : P ⟶ Q) (m : (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj P ⟶
      (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj Q)
    (hm : m = (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map f) :
    (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app P ≫
        m.val =
      f ≫ (PresheafOfModules.sheafificationAdjunction
        (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app Q :=
  hm ▸ (sheafificationUnit_naturality A₂ h₂ f).symm

/-- `extendScalarsSheafifyIso` on sections of `A₂ ⊗ P`. -/
theorem sheafificationUnit_comp_extendScalarsSheafifyIso_hom_val
    (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
          ((changeOfRings θ).obj P) ≫
        (extendScalarsSheafifyIso θ h₁ h₂ P).hom.val =
      (changeOfRings θ).map
          ((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₁ h₁) (𝟙 _)).unit.app P) ≫
        (PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
          ((changeOfRings θ).obj
            ((PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _)).obj P).val) :=
  unit_comp_val_eq_of_eq_map h₂ _ _ (extendScalarsSheafifyIso_hom_eq_map_unit θ h₁ h₂ P)

/-- The isomorphism of the sheafification of `P ⊗ Q` with the tensor product of those of `P` and
`Q`, on sections. -/
theorem sheafificationUnit_comp_tensorSheafifyIso_hom_val
    (P Q : PresheafOfModules.{w} (ringPresheaf A₂)) :
    (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
          (P ⊗ Q) ≫ (tensorSheafifyIso A₂ h₂ P Q).hom.val =
      ((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app P ⊗ₘ
          (PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app Q) ≫
        (PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
          (((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj P).val ⊗
            ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj Q).val) :=
  unit_comp_val_eq_of_eq_map h₂ _ _ (tensorSheafifyIso_hom_eq A₂ h₂ P Q)

open scoped TensorProduct in
/-- The unit of extension of scalars sends `x` to the image of `1 ⊗ x`. -/
theorem extendRestrictScalarsAdjunction_unit_app_one_tmul
    (L : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) (V : Cᵒᵖ) (x : L.val.obj V) :
    (((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L).val.app V).hom x =
      letI := (θ.app V).hom.toAlgebra
      ((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
          ((changeOfRings θ).obj L.val)).app V ((1 : A₂.obj V) ⊗ₜ[A₁.obj V] x) := by
  rw [show ((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L).val
      = (SheafOfModules.forget (commRingSheaf J A₁ h₁)).map
          ((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L) from rfl,
    forget_map_extendRestrictScalarsAdjunction_unit_app, PresheafOfModules.comp_app]
  rw (transparency := .default) [ModuleCat.hom_comp, LinearMap.comp_apply,
    changeOfRingsAdjunction_unit_app_apply]

/-- The units of the two adjunctions of sheafification agree. -/
private theorem sheafificationForgetAdjunction_unit_app_eq {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (h : Presheaf.IsSheaf J (ringPresheaf A)) (M : PresheafOfModules.{w} (ringPresheaf A)) :
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) h⟩).unit.app M =
      (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A h) (𝟙 _)).unit.app M ≫
        ((DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) h⟩).hom.app
            M).val := by
  ext X x
  exact (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) h⟩ M X x).trans
    (PresheafOfModules.hom_congr_apply
      (DCAG.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) h⟩ M) X x).symm

end UnitFormulas

section TensorIso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
  (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁))

/-- The underlying morphism of presheaves of `extendScalarsTensorIso`. -/
private theorem extendScalarsTensorIso_hom_val :
    (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).hom.val ≫
        ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
          ((changeOfRings θ).map ((DCAG.SheafOfModules.Tensor.sheafificationIso
            ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).hom.app
              (F.val ⊗ G.val : PresheafOfModules.{w} (ringPresheaf A₁))).val)).val ≫
        (extendScalarsTensorIso θ h₁ h₂ F G).hom.val =
      ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
            (changeOfRingsTensorObjIso θ F.val G.val).hom).val ≫
        (tensorSheafifyIso A₂ h₂ ((changeOfRings θ).obj F.val)
          ((changeOfRings θ).obj G.val)).hom.val ≫
        ((DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).hom.app
            (((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                  ((changeOfRings θ).obj F.val)).val ⊗
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                  ((changeOfRings θ).obj G.val)).val :
              PresheafOfModules.{w} (ringPresheaf A₂))).val :=
  congrArg SheafOfModules.Hom.val
    (extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom θ h₁ h₂ F G)

/-- The extension of scalars of the unit of sheafification, for the two forms of the sheafification.
-/
private theorem changeOfRings_map_sheafificationUnit :
    (changeOfRings θ).map
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).unit.app
            (F.val ⊗ G.val : PresheafOfModules.{w} (ringPresheaf A₁))) =
      (changeOfRings θ).map ((PresheafOfModules.sheafificationAdjunction
          (R := commRingSheaf J A₁ h₁) (𝟙 _)).unit.app (F.val ⊗ G.val)) ≫
        (changeOfRings θ).map ((DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).hom.app
            (F.val ⊗ G.val : PresheafOfModules.{w} (ringPresheaf A₁))).val :=
  (congrArg (changeOfRings θ).map (sheafificationForgetAdjunction_unit_app_eq h₁ _)).trans
    ((changeOfRings θ).map_comp _ _)

/-- The isomorphism of the extension of scalars of `F ⊗ G` with the tensor product of those of `F`
and `G`, on sections. -/
theorem sheafificationUnit_comp_extendScalarsTensorIso_hom_val :
    (changeOfRings θ).map
          ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
            ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).unit.app
              (F.val ⊗ G.val : PresheafOfModules.{w} (ringPresheaf A₁))) ≫
        ((PresheafOfModules.sheafificationAdjunction
              (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
            ((changeOfRings θ).obj
              ((DCAG.SheafOfModules.Tensor.sheafification
                ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).obj
                  (F.val ⊗ G.val)).val) ≫
          (extendScalarsTensorIso θ h₁ h₂ F G).hom.val) =
      (changeOfRingsTensorObjIso θ F.val G.val).hom ≫
        (((PresheafOfModules.sheafificationAdjunction
              (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app ((changeOfRings θ).obj F.val) ⊗ₘ
            (PresheafOfModules.sheafificationAdjunction
              (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app ((changeOfRings θ).obj G.val)) ≫
          (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
            ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).unit.app
            (((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                  ((changeOfRings θ).obj F.val)).val ⊗
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                  ((changeOfRings θ).obj G.val)).val :
              PresheafOfModules.{w} (ringPresheaf A₂))) := by
  refine (eq_whisker (changeOfRings_map_sheafificationUnit θ h₁ F G) _).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (whisker_eq _ ((reassoc_of% (sheafificationUnit_naturality A₂ h₂
    ((changeOfRings θ).map ((DCAG.SheafOfModules.Tensor.sheafificationIso
      ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).hom.app
        (F.val ⊗ G.val : PresheafOfModules.{w} (ringPresheaf A₁))).val))) _)).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (eq_whisker
    (sheafificationUnit_comp_extendScalarsSheafifyIso_hom_val θ h₁ h₂ (F.val ⊗ G.val)).symm _).trans
      ((Category.assoc _ _ _).trans ((whisker_eq _
        (extendScalarsTensorIso_hom_val θ h₁ h₂ F G)).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker (sheafificationUnit_naturality A₂ h₂
    (changeOfRingsTensorObjIso θ F.val G.val).hom).symm _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ ?_)))
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker
    (sheafificationUnit_comp_tensorSheafifyIso_hom_val h₂
      ((changeOfRings θ).obj F.val) ((changeOfRings θ).obj G.val)) _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _
        (sheafificationForgetAdjunction_unit_app_eq h₂
          (((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
              ((changeOfRings θ).obj F.val)).val ⊗
            ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
              ((changeOfRings θ).obj G.val)).val)).symm)))

open scoped TensorProduct in
/-- `extendScalarsTensorIso` sends the image of `a ⊗ b` to the tensor product of the images. -/
theorem extendScalarsTensorIso_hom_val_app_unit_tmul (U : Cᵒᵖ)
    (a : F.val.obj U) (b : G.val.obj U) :
    ((extendScalarsTensorIso θ h₁ h₂ F G).hom.val.app U).hom
        ((((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app
              (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat)
          h₁⟩).obj F).obj G)).val.app U).hom
          (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
              ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).unit.app
                (F.val ⊗ G.val : PresheafOfModules.{w} (ringPresheaf A₁))).app U
            (a ⊗ₜ[(A₁ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b))) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).unit.app
          (((extendScalars J θ h₁ h₂).obj F).val ⊗ ((extendScalars J θ h₁ h₂).obj G).val :
            PresheafOfModules.{w} (ringPresheaf A₂))).app U
        ((((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app F).val.app U).hom a ⊗ₜ
          (((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app G).val.app U).hom b) := by
  refine (congrArg (fun z ↦ ((extendScalarsTensorIso θ h₁ h₂ F G).hom.val.app U).hom z)
    (extendRestrictScalarsAdjunction_unit_app_one_tmul θ h₁ h₂
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat)
          h₁⟩).obj F).obj G) U _)).trans ?_
  let := (θ.app U).hom.toAlgebra
  refine (CategoryTheory.congr_fun
    (congrArg (fun m ↦ PresheafOfModules.Hom.app m U)
      (sheafificationUnit_comp_extendScalarsTensorIso_hom_val θ h₁ h₂ F G))
    ((1 : A₂.obj U) ⊗ₜ[A₁.obj U]
      (show (F.val ⊗ G.val).obj U from
        a ⊗ₜ[(A₁ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b))).trans ?_
  rw [extendRestrictScalarsAdjunction_unit_app_one_tmul θ h₁ h₂ F U a,
    extendRestrictScalarsAdjunction_unit_app_one_tmul θ h₁ h₂ G U b]
  rfl

end TensorIso

end DCAG.Sheaves.RingedToposModules
