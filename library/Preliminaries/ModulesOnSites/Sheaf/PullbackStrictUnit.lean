/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackStrictUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence

/-!
# The unit of the monoidal structures on the pullback of modules

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open DCAG.RingedSpace DCAG.PullbackMonoidalSheaf RingedSpaceModuleAdjunction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace DCAG.PullbackStrictUnit

attribute [local instance] PresheafOfModules.pushforwardLaxMonoidal
attribute [local instance] PresheafOfModules.pullbackOplaxMonoidal

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### The adjunctions -/

/-- The functor from sheaves to presheaves of modules on a ringed space. -/
def forgetRestrict (Z : RingedSpace.{u, u}) :
    SheafOfModules.{u} (structureRingSheaf Z) ⥤
      PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) :=
  SheafOfModules.forget (structureRingSheaf Z) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureRingSheaf Z).obj)

/-- The adjunction of sheafification on a ringed space. -/
def sheafAdj (Z : RingedSpace.{u, u}) : sheafifyFunctor Z ⊣ forgetRestrict Z :=
  PresheafOfModules.sheafificationAdjunction (𝟙 (structureRingSheaf Z).obj)

/-- The morphism `O_Y ⟶ f_* O_X`. -/
abbrev structureHom (f : X ⟶ Y) := DCAG.PullbackMonoidal.structurePresheafHom f

/-- The pullback of presheaves of modules. -/
abbrev presPullback (f : X ⟶ Y) := PresheafOfModules.pullback.{u} (structureHom f)

/-- The presheaf `O_Z` as a module. -/
abbrev presUnit (Z : RingedSpace.{u, u}) :
    PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := 𝟙_ _

/-- The adjunction of sheafification followed by the pullback of sheaves. -/
def adj1 (f : X ⟶ Y) :
    sheafifyFunctor Y ⋙ pullbackFunctor f ⊣ pushforwardFunctor f ⋙ forgetRestrict Y :=
  (sheafAdj Y).comp (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f))

/-- The adjunction of the pullback of presheaves followed by sheafification. -/
def adj2 (f : X ⟶ Y) :
    presPullback f ⋙ sheafifyFunctor X ⊣
      forgetRestrict X ⋙ PresheafOfModules.pushforward.{u} (structureHom f) :=
  (PresheafOfModules.pullbackPushforwardAdjunction (structureHom f)).comp (sheafAdj X)

/-! ### The presheaf level -/

/-- The adjoint of `f^* O_Y ⟶ O_X` of presheaves is `O_Y ⟶ f_* O_X`. -/
theorem homEquiv_eta :
    (PresheafOfModules.pullbackPushforwardAdjunction (structureHom f)).unit.app (presUnit Y) ≫
        (PresheafOfModules.pushforward.{u} (structureHom f)).map (η (presPullback f)) =
      PresheafOfModules.pushforwardEpsilon (structureHom f) :=
  (Adjunction.homEquiv_apply _ _ _ _).symm.trans
    (Equiv.apply_symm_apply _ (ε (PresheafOfModules.pushforward.{u} (structureHom f))))

/-- The morphism `O_Y ⟶ f_* O_X` of presheaves is that of sheaves. -/
theorem pushforwardEpsilon_eq :
    PresheafOfModules.pushforwardEpsilon (structureHom f) =
      (forgetRestrict Y).map (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) := by
  refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  refine Eq.trans (PresheafOfModules.pushforwardEpsilon_app_apply (structureHom f) U a) ?_
  exact (SheafOfModules.unitToPushforwardObjUnit_val_app_apply (structureSheafHom f) a).symm

/-- If `a ≫ F.map g = b`, then `a ≫ F.map (g ≫ h) = b ≫ F.map h`. -/
private theorem comp_map_comp_of_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {W : D} {X Y Z : C} {a : W ⟶ F.obj X} {g : X ⟶ Y} (h : Y ⟶ Z) {b : W ⟶ F.obj Y}
    (H : a ≫ F.map g = b) : a ≫ F.map (g ≫ h) = b ≫ F.map h :=
  (congrArg (fun z ↦ a ≫ z) (F.map_comp g h)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun z ↦ z ≫ F.map h) H))

/-- The sheafification of `f^* O_Y ⟶ O_X` restricts to that of presheaves. -/
theorem unit_comp_map_eta :
    (sheafAdj X).unit.app ((presPullback f).obj (presUnit Y)) ≫
      (forgetRestrict X).map
        ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom) =
      η (presPullback f) :=
  have h2 : (sheafAdj X).unit.app ((presPullback f).obj (presUnit Y)) ≫
        (forgetRestrict X).map ((sheafifyFunctor X).map (η (presPullback f))) =
      η (presPullback f) ≫ (sheafAdj X).unit.app (presUnit X) :=
    ((sheafAdj X).unit.naturality (η (presPullback f))).symm
  have h3 : (sheafAdj X).unit.app (presUnit X) ≫
        (forgetRestrict X).map ((sheafifyUnitIso X).hom) =
      CategoryStruct.id (presUnit X) :=
    (sheafAdj X).right_triangle_components (SheafOfModules.unit (structureRingSheaf X))
  (comp_map_comp_of_eq (forgetRestrict X) (sheafifyUnitIso X).hom h2).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ η (presPullback f) ≫ z) h3).trans (Category.comp_id _)))

/-- The adjoint of the sheafified `f^* O_Y ⟶ O_X` of presheaves is `O_Y ⟶ f_* O_X`. -/
theorem adj2_unit_comp :
    (adj2 f).unit.app (presUnit Y) ≫
        (forgetRestrict X ⋙ PresheafOfModules.pushforward.{u} (structureHom f)).map
          ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom) =
      PresheafOfModules.pushforwardEpsilon (structureHom f) :=
  have hu : (adj2 f).unit.app (presUnit Y) =
      (PresheafOfModules.pullbackPushforwardAdjunction (structureHom f)).unit.app (presUnit Y) ≫
        (PresheafOfModules.pushforward.{u} (structureHom f)).map
          ((sheafAdj X).unit.app ((presPullback f).obj (presUnit Y))) :=
    Adjunction.comp_unit_app _ _ _
  have hcomp : (PresheafOfModules.pushforward.{u} (structureHom f)).map
          ((sheafAdj X).unit.app ((presPullback f).obj (presUnit Y))) ≫
        (PresheafOfModules.pushforward.{u} (structureHom f)).map ((forgetRestrict X).map
          ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom)) =
      (PresheafOfModules.pushforward.{u} (structureHom f)).map (η (presPullback f)) :=
    (Functor.map_comp _ _ _).symm.trans (congrArg
      (fun z ↦ (PresheafOfModules.pushforward.{u} (structureHom f)).map z) (unit_comp_map_eta f))
  ((congrArg (fun z ↦ z ≫ (forgetRestrict X ⋙
          PresheafOfModules.pushforward.{u} (structureHom f)).map
        ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom)) hu).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ (PresheafOfModules.pullbackPushforwardAdjunction
          (structureHom f)).unit.app (presUnit Y) ≫ z) hcomp).trans (homEquiv_eta f))))

/-- The adjoint of `f^* O_Y ⟶ O_X`, after the sheafification of `O_Y`. -/
private theorem unit_app_comp_map_unitComparison :
    (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
          ((sheafifyFunctor Y).obj (presUnit Y)) ≫
        (pushforwardFunctor f).map ((pullbackFunctor f).map ((sheafifyUnitIso Y).hom) ≫
          DCAG.PullbackAlgebra.unitComparison f) =
      (sheafifyUnitIso Y).hom ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f) :=
  have hnat : (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
          ((sheafifyFunctor Y).obj (presUnit Y)) ≫
        (pushforwardFunctor f).map ((pullbackFunctor f).map ((sheafifyUnitIso Y).hom)) =
      (sheafifyUnitIso Y).hom ≫
        (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
          (SheafOfModules.unit (structureRingSheaf Y)) :=
    ((SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.naturality
      ((sheafifyUnitIso Y).hom)).symm
  have htrans : (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
          (SheafOfModules.unit (structureRingSheaf Y)) ≫
        (pushforwardFunctor f).map (DCAG.PullbackAlgebra.unitComparison f) =
      SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f) :=
    (Adjunction.homEquiv_apply _ _ _ _).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (structureSheafHom f))
  (comp_map_comp_of_eq (pushforwardFunctor f) _ hnat).trans
    ((Category.assoc _ _ _).trans (congrArg (fun z ↦ (sheafifyUnitIso Y).hom ≫ z) htrans))

/-- The adjoint of `f^* O_Y ⟶ O_X` of sheaves is `O_Y ⟶ f_* O_X`. -/
theorem adj1_unit_comp :
    (adj1 f).unit.app (presUnit Y) ≫
        (pushforwardFunctor f ⋙ forgetRestrict Y).map
          ((pullbackFunctor f).map ((sheafifyUnitIso Y).hom) ≫
            DCAG.PullbackAlgebra.unitComparison f) =
      (forgetRestrict Y).map (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) :=
  have hu : (adj1 f).unit.app (presUnit Y) =
      (sheafAdj Y).unit.app (presUnit Y) ≫ (forgetRestrict Y).map
        ((SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
          ((sheafifyFunctor Y).obj (presUnit Y))) :=
    Adjunction.comp_unit_app _ _ _
  have htri : (sheafAdj Y).unit.app (presUnit Y) ≫
        (forgetRestrict Y).map ((sheafifyUnitIso Y).hom) = CategoryStruct.id (presUnit Y) :=
    (sheafAdj Y).right_triangle_components (SheafOfModules.unit (structureRingSheaf Y))
  have htail : (sheafAdj Y).unit.app (presUnit Y) ≫
        (forgetRestrict Y).map ((sheafifyUnitIso Y).hom ≫
          SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) =
      (forgetRestrict Y).map
        (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) :=
    (comp_map_comp_of_eq (forgetRestrict Y) _ htri).trans (Category.id_comp _)
  have hmid : (forgetRestrict Y).map
          ((SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
            ((sheafifyFunctor Y).obj (presUnit Y))) ≫
        (pushforwardFunctor f ⋙ forgetRestrict Y).map
          ((pullbackFunctor f).map ((sheafifyUnitIso Y).hom) ≫
            DCAG.PullbackAlgebra.unitComparison f) =
      (forgetRestrict Y).map ((sheafifyUnitIso Y).hom ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) :=
    (Functor.map_comp (forgetRestrict Y)
        ((SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)).unit.app
          ((sheafifyFunctor Y).obj (presUnit Y)))
        ((pushforwardFunctor f).map ((pullbackFunctor f).map ((sheafifyUnitIso Y).hom) ≫
          DCAG.PullbackAlgebra.unitComparison f))).symm.trans
      (congrArg (fun z ↦ (forgetRestrict Y).map z) (unit_app_comp_map_unitComparison f))
  (congrArg (fun z ↦ z ≫ (pushforwardFunctor f ⋙ forgetRestrict Y).map
        ((pullbackFunctor f).map ((sheafifyUnitIso Y).hom) ≫
          DCAG.PullbackAlgebra.unitComparison f)) hu).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ (sheafAdj Y).unit.app (presUnit Y) ≫ z) hmid).trans htail))

/-! ### The localized monoidal structure -/

section Localized

attribute [local instance] DCAG.PullbackMonoidalSheaf.monoidalCategory
attribute [local instance] DCAG.PullbackMonoidalSheaf.sheafifyFunctorMonoidal
attribute [local instance] DCAG.PullbackMonoidalSheaf.sheafifiedPresheafPullbackMonoidal
attribute [local instance] DCAG.PullbackMonoidalSheaf.pullbackMonoidal
attribute [local instance] DCAG.PullbackMonoidal.presheafPullbackMonoidal

/-- The morphism `f^* O_Y ⟶ O_X` of the localized monoidal structure. -/
def etaLoc (f : X ⟶ Y) :
    (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) ⟶
      SheafOfModules.unit (structureRingSheaf X) :=
  η (pullbackFunctor f)

/-- The morphism `O_X ⟶ f^* O_Y` of the localized monoidal structure. -/
def epsLoc (f : X ⟶ Y) :
    SheafOfModules.unit (structureRingSheaf X) ⟶
      (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) :=
  ε (pullbackFunctor f)

/-- `epsLoc` is inverse to `etaLoc`. -/
theorem etaLoc_epsLoc : etaLoc f ≫ epsLoc f =
    CategoryStruct.id ((pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y))) :=
  Functor.Monoidal.η_ε (pullbackFunctor f)

/-- `etaLoc` is the morphism `f^* O_Y ⟶ O_X` of sheaves of modules. -/
theorem etaLoc_eq : etaLoc f = DCAG.PullbackAlgebra.unitComparison f :=
  have hfactor : etaLoc f =
      (pullbackFunctor f).map ((sheafifyUnitIso Y).inv) ≫
        ((liftingIso f).hom.app (presUnit Y) ≫
          ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom)) := rfl
  have huniq : (adj1 f).unit.app (presUnit Y) ≫
        (pushforwardFunctor f ⋙ forgetRestrict Y).map ((liftingIso f).hom.app (presUnit Y)) =
      (adj2 f).unit.app (presUnit Y) :=
    Adjunction.unit_leftAdjointUniq_hom_app (adj1 f) (adj2 f) (presUnit Y)
  have hB : (adj2 f).unit.app (presUnit Y) ≫
        (pushforwardFunctor f ⋙ forgetRestrict Y).map
          ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom) =
      PresheafOfModules.pushforwardEpsilon (structureHom f) := adj2_unit_comp f
  have hLHS : (adj1 f).unit.app (presUnit Y) ≫
        (pushforwardFunctor f ⋙ forgetRestrict Y).map
          ((liftingIso f).hom.app (presUnit Y) ≫
            ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom)) =
      PresheafOfModules.pushforwardEpsilon (structureHom f) :=
    (comp_map_comp_of_eq (pushforwardFunctor f ⋙ forgetRestrict Y) _ huniq).trans hB
  have hcontract : (liftingIso f).hom.app (presUnit Y) ≫
        ((sheafifyFunctor X).map (η (presPullback f)) ≫ (sheafifyUnitIso X).hom) =
      (pullbackFunctor f).map ((sheafifyUnitIso Y).hom) ≫
        DCAG.PullbackAlgebra.unitComparison f :=
    ((adj1 f).homEquiv (presUnit Y)
        (SheafOfModules.unit (structureRingSheaf X))).injective
      ((Adjunction.homEquiv_apply _ _ _ _).trans
        ((hLHS.trans ((pushforwardEpsilon_eq f).trans (adj1_unit_comp f).symm)).trans
          (Adjunction.homEquiv_apply _ _ _ _).symm))
  hfactor.trans
    ((congrArg (fun z ↦ (pullbackFunctor f).map ((sheafifyUnitIso Y).inv) ≫ z) hcontract).trans
      (Iso.inv_hom_id_assoc ((pullbackFunctor f).mapIso (sheafifyUnitIso Y)) _))

end Localized

/-! ### The strict monoidal structure -/

section Strict

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
attribute [local instance] DCAG.PullbackGradedAlgebra.pullbackStrictMonoidal

/-- The morphism `O_X ⟶ f^* O_Y` of the strict monoidal structure. -/
def epsStrict (f : X ⟶ Y) :
    SheafOfModules.unit (structureRingSheaf X) ⟶
      (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) :=
  ε (pullbackFunctor f)

/-- The morphism `f^* O_Y ⟶ O_X` of the strict monoidal structure. -/
def etaStrict (f : X ⟶ Y) :
    (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) ⟶
      SheafOfModules.unit (structureRingSheaf X) :=
  η (pullbackFunctor f)

/-- The morphisms `O_X ⟶ f^* O_Y` of the two structures agree. -/
theorem epsStrict_eq : epsStrict f = epsLoc f :=
  (show epsStrict f = epsLoc f ≫ (pullbackFunctor f).map
      (CategoryStruct.id (SheafOfModules.unit (structureRingSheaf Y))) from rfl).trans
    ((congrArg (fun z ↦ epsLoc f ≫ z)
        (CategoryTheory.Functor.map_id (pullbackFunctor f)
          (SheafOfModules.unit (structureRingSheaf Y)))).trans (Category.comp_id _))

/-- The morphisms `f^* O_Y ⟶ O_X` of the two structures agree. -/
theorem etaStrict_eq : etaStrict f = etaLoc f :=
  have hεη : epsStrict f ≫ etaStrict f =
      CategoryStruct.id (SheafOfModules.unit (structureRingSheaf X)) :=
    Functor.Monoidal.ε_η (pullbackFunctor f)
  (Category.id_comp (etaStrict f)).symm.trans
    ((congrArg (fun z ↦ z ≫ etaStrict f) (etaLoc_epsLoc f).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun z ↦ etaLoc f ≫ z)
            ((congrArg (fun z ↦ z ≫ etaStrict f) (epsStrict_eq f).symm).trans hεη)).trans
          (Category.comp_id _))))

/-- The morphism `f^* O_Y ⟶ O_X` of the monoidal functor `f^*` is `pullbackUnitComparison`. -/
theorem eta_pullbackFunctor :
    η (pullbackFunctor f) = DCAG.PullbackTensorCoherence.pullbackUnitComparison f :=
  (etaStrict_eq f).trans (etaLoc_eq f)

/-- The morphism `O_X ⟶ f^* O_Y` of the monoidal functor `f^*` is the inverse of
`pullbackUnitComparison`. -/
theorem epsilon_pullbackFunctor :
    ε (pullbackFunctor f) =
      inv (DCAG.PullbackTensorCoherence.pullbackUnitComparison f) :=
  IsIso.eq_inv_of_hom_inv_id
    ((congrArg (fun z ↦ z ≫ ε (pullbackFunctor f)) (eta_pullbackFunctor f).symm).trans
      (Functor.Monoidal.η_ε (pullbackFunctor f)))

/-- The unit of `f^* A` is the pullback of that of `A`, after `O_X ≅ f^* O_Y`. -/
theorem pullbackOne_eq
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)) :
    DCAG.PullbackGradedAlgebra.pullbackOne f A =
      inv (DCAG.PullbackTensorCoherence.pullbackUnitComparison f) ≫
        (pullbackFunctor f).map (SheafOfModules.GradedAlgebra.oneHom A) :=
  congrArg (fun z ↦ z ≫ (pullbackFunctor f).map
    (SheafOfModules.GradedAlgebra.oneHom A)) (epsilon_pullbackFunctor f)

/-- The isomorphism `f^* O_Y ≅ O_X` followed by the unit of `f^* A` is the pullback of the unit of
`A`. -/
theorem pullbackUnitComparison_comp_pullbackOne
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)) :
    DCAG.PullbackTensorCoherence.pullbackUnitComparison f ≫
        DCAG.PullbackGradedAlgebra.pullbackOne f A =
      (pullbackFunctor f).map (SheafOfModules.GradedAlgebra.oneHom A) :=
  (congrArg (fun z ↦ DCAG.PullbackTensorCoherence.pullbackUnitComparison f ≫ z)
      (pullbackOne_eq f A)).trans
    (IsIso.hom_inv_id_assoc (DCAG.PullbackTensorCoherence.pullbackUnitComparison f) _)

end Strict

end DCAG.PullbackStrictUnit
