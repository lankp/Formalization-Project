/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.Localization.SlicePostContinuous
public import Preliminaries.Tags.StacksAttribute

/-!
# Slices of an equivalence of ringed sites

Let `e : Y.C ≌ X.C` be an equivalence of the sites of two ringed sites, continuous in both
directions.

## References

* [Stacks Project, Tag 04J5](https://stacks.math.columbia.edu/tag/04J5)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open DCAG.PresheafOfModules.InternalHom

universe u v w m u' v'

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (e : C ≌ D) [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]

/-- The functor `C/W ⥤ D/e(W)` of an equivalence of sites `e` is continuous. -/
instance postEquivFunctorIsContinuous (W : C) :
    (Over.postEquiv (X := W) e).functor.IsContinuous (J.over W) (K.over (e.functor.obj W)) :=
  Functor.isContinuous_overPost J K e.functor W

/-- The inverse `D/e(W) ⥤ C/W` is continuous. -/
instance postEquivInverseIsContinuous (W : C) :
    (Over.postEquiv (X := W) e).inverse.IsContinuous (K.over (e.functor.obj W)) (J.over W) := by
  have h₁ : (Over.post (X := e.functor.obj W) e.inverse).IsContinuous (K.over (e.functor.obj W))
      (J.over (e.inverse.obj (e.functor.obj W))) :=
    Functor.isContinuous_overPost K J e.inverse _
  have h₂ : (Over.map (e.unitIso.inv.app W)).IsContinuous
      (J.over ((e.functor ⋙ e.inverse).obj W)) (J.over ((𝟭 C).obj W)) := inferInstance
  exact Functor.isContinuous_comp _ _ _ (J.over (e.inverse.obj (e.functor.obj W))) _

end CategoryTheory.Over

namespace DCAG.SheafOfModules.InternalHom

section SliceEquivalence

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
  [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
  (φ : (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
    (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  (ψ : (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶
    (eqv.inverse.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))

/-- The morphism `φ : O_Y ⟶ e_* O_X` over an object `W`. -/
def siteEquivPhiOver (W : Y.C) :
    ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O).over W) ⟶
      (((Over.postEquiv (X := W) eqv).functor).sheafPushforwardContinuous RingCat.{w}
        (Y.J.over W) (X.J.over (eqv.functor.obj W))).obj
          ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (eqv.functor.obj W)) :=
  ⟨Functor.whiskerLeft (Over.forget W).op φ.hom⟩

/-- The morphism `ψ : O_X ⟶ (e⁻¹)_* O_Y` over an object `W`. -/
def siteEquivPsiOver (W : Y.C) :
    ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (eqv.functor.obj W)) ⟶
      (((Over.postEquiv (X := W) eqv).inverse).sheafPushforwardContinuous RingCat.{w}
        (X.J.over (eqv.functor.obj W)) (Y.J.over W)).obj
          ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O).over W) :=
  ⟨Functor.whiskerLeft (Over.forget (eqv.functor.obj W)).op ψ.hom⟩

variable
  (H₁ : Functor.whiskerRight (NatTrans.op eqv.counit)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj =
    ψ.hom ≫ eqv.inverse.op.whiskerLeft φ.hom)
  (H₂ : φ.hom ≫ eqv.functor.op.whiskerLeft ψ.hom ≫
    Functor.whiskerRight (NatTrans.op eqv.unit) (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj =
      𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj)

/-- The modules on `X.C/e(W)` and on `Y.C/W` are equivalent. -/
def siteEquivModulesOver (W : Y.C) :
    _root_.SheafOfModules.{m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (eqv.functor.obj W)) ≌
      _root_.SheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O).over W) :=
  _root_.SheafOfModules.pushforwardPushforwardEquivalence (Over.postEquiv (X := W) eqv)
    (siteEquivPhiOver eqv φ W) (siteEquivPsiOver eqv ψ W)
    (by
      ext T : 2
      exact congrArg (fun t ↦ NatTrans.app t (op T.unop.left)) H₁)
    (by
      ext T : 2
      exact congrArg (fun t ↦ NatTrans.app t (op T.unop.left)) H₂)

end SliceEquivalence

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous

section OfIso

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (eqv : C ≌ D) [eqv.functor.IsContinuous J K] [eqv.inverse.IsContinuous K J]
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  (φ : S ⟶ (eqv.functor.sheafPushforwardContinuous RingCat.{w} J K).obj R)
  [hφ : IsIso φ]

/-- The morphism `R ⟶ (e⁻¹)_* S` that an isomorphism `φ : S ≅ e_* R` determines. -/
def inverseStructureMapOfIso :
    R ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj S :=
  ⟨Functor.whiskerRight (NatTrans.op eqv.counit) R.obj ≫
    Functor.whiskerLeft eqv.inverse.op (inv φ.hom)⟩

/-- The compatibility of `φ` and `inverseStructureMapOfIso` with the counit of `e`. -/
theorem whiskerRight_counit_eq_inverseStructureMapOfIso :
    Functor.whiskerRight (NatTrans.op eqv.counit) R.obj =
      (inverseStructureMapOfIso eqv φ).hom ≫ eqv.inverse.op.whiskerLeft φ.hom := by
  ext W x
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id φ.hom) (eqv.inverse.op.obj W))
    ((RingCat.Hom.hom (R.obj.map (eqv.counit.app W.unop).op)) x)).symm

/-- The compatibility of `φ` and `inverseStructureMapOfIso` with the unit of `e`. -/
theorem comp_inverseStructureMapOfIso_unit :
    φ.hom ≫ eqv.functor.op.whiskerLeft (inverseStructureMapOfIso eqv φ).hom ≫
      Functor.whiskerRight (NatTrans.op eqv.unit) S.obj = 𝟙 S.obj := by
  ext W : 2
  obtain ⟨W⟩ := W
  have hn := φ.hom.naturality (eqv.unit.app W).op
  dsimp only [Functor.id_obj, Functor.op_obj, unop_op, Functor.comp_obj, Functor.op_map] at hn
  have hi : (inv φ.hom).app (op (eqv.inverse.obj (eqv.functor.obj W))) ≫
      φ.hom.app (op (eqv.inverse.obj (eqv.functor.obj W))) = 𝟙 _ :=
    (asIso φ.hom).inv_hom_id_app _
  simp only [inverseStructureMapOfIso, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatTrans.op_app, NatTrans.id_app, Category.assoc]
  rw [← cancel_mono (φ.hom.app (op W))]
  dsimp only [Functor.id_obj, Functor.op_obj, unop_op, Functor.comp_obj]
  simp only [Category.assoc, Category.id_comp]
  rw [hn, ← Category.assoc ((inv φ.hom).app _) (φ.hom.app _), hi, Category.id_comp]
  change φ.hom.app (op W) ≫ R.obj.map (eqv.counit.app (eqv.functor.obj W)).op ≫
      R.obj.map (eqv.functor.map (eqv.unit.app W)).op = φ.hom.app (op W)
  have ht : eqv.functor.map (eqv.unit.app W) ≫ eqv.counit.app (eqv.functor.obj W) = 𝟙 _ :=
    eqv.functor_unit_comp W
  rw [← Functor.map_comp, ← op_comp, ht]
  simp only [Functor.id_obj, Functor.op_obj, op_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id (φ.hom.app (op W))

/-- The modules on `D/e(W)` and on `C/W` are equivalent, for an isomorphism `φ : S ≅ e_* R`. -/
def siteEquivModulesOverOfIso (W : C) :
    _root_.SheafOfModules.{m} (R.over (eqv.functor.obj W)) ≌
      _root_.SheafOfModules.{m} (S.over W) :=
  _root_.SheafOfModules.pushforwardPushforwardEquivalence (Over.postEquiv (X := W) eqv)
    (⟨Functor.whiskerLeft (Over.forget W).op φ.hom⟩ :
      (S.over W) ⟶ (((Over.postEquiv (X := W) eqv).functor).sheafPushforwardContinuous
        RingCat.{w} (J.over W) (K.over (eqv.functor.obj W))).obj (R.over (eqv.functor.obj W)))
    (⟨Functor.whiskerLeft (Over.forget (eqv.functor.obj W)).op
        (inverseStructureMapOfIso eqv φ).hom⟩ :
      (R.over (eqv.functor.obj W)) ⟶
        (((Over.postEquiv (X := W) eqv).inverse).sheafPushforwardContinuous RingCat.{w}
          (K.over (eqv.functor.obj W)) (J.over W)).obj (S.over W))
    (by
      ext T : 2
      exact congrArg (fun t ↦ NatTrans.app t (op T.unop.left))
        (whiskerRight_counit_eq_inverseStructureMapOfIso eqv φ))
    (by
      ext T : 2
      exact congrArg (fun t ↦ NatTrans.app t (op T.unop.left))
        (comp_inverseStructureMapOfIso_unit eqv φ))

end OfIso

section PsiOfIso

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (eqv : Y.C ≌ X.C)
  [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
  (φ : (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
    (eqv.functor.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  [hφ : IsIso φ]

/-- An isomorphism of sheaves of rings is one of presheaves. -/
instance isIso_hom_of_isIso : IsIso φ.hom :=
  inferInstanceAs (IsIso ((sheafToPresheaf Y.J RingCat.{w}).map φ))

/-- The morphism `O_X ⟶ (e⁻¹)_* O_Y` that an isomorphism `φ : O_Y ≅ e_* O_X` determines. -/
def psiOfIso : (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶
    (eqv.inverse.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) :=
  inverseStructureMapOfIso eqv φ

/-- The compatibility of `φ` and `psiOfIso` with the counit of `e`. -/
theorem psiOfIso_counit :
    Functor.whiskerRight (NatTrans.op eqv.counit) (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj =
      (psiOfIso eqv φ).hom ≫ eqv.inverse.op.whiskerLeft φ.hom :=
  whiskerRight_counit_eq_inverseStructureMapOfIso eqv φ

/-- The compatibility of `φ` and `psiOfIso` with the unit of `e`. -/
theorem psiOfIso_unit :
    φ.hom ≫ eqv.functor.op.whiskerLeft (psiOfIso eqv φ).hom ≫
      Functor.whiskerRight (NatTrans.op eqv.unit) (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj =
        𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj :=
  comp_inverseStructureMapOfIso_unit eqv φ

end PsiOfIso

end DCAG.SheafOfModules.InternalHom
