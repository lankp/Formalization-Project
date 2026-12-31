/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartPushComponentFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartHomEquivComponent

/-!
# The comparison `chartSchemeModuleIsoChartPush` on sections

## Main results

* `chartPushEquiv_chartSchemeModuleIsoChartPush_apply`: it is compatible with the identifications of
  the sections with those over étale charts.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)

/-! ### The two sections identifications of a chart restriction -/

/-- The equivalence `chartPushEquiv` is given by the equality `chartPush_obj`. -/
theorem chartPushEquiv_eq_eqToHom_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) (w : (chartPush B S hS X M A).val.obj (op V)) :
    chartPushEquiv B S hS X M A V w = (eqToHom (chartPush_obj B S hS X M A V)).hom w :=
  DCAG.ModuleCat.eqToIso_toLinearEquiv_apply (chartPush_obj B S hS X M A V) w

/-- An equality of sheaves of modules with `chartPush`, on a section, followed by `chartPush_obj`.
-/
theorem eqToHom_chartPush_obj_eqToIso_hom_val_app_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens)
    {P : SheafOfModules.{u} (chartScheme A).ringCatSheaf}
    (h : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X M hM A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) = P)
    {W : ModuleCat.{u} ↑((chartScheme A).ringCatSheaf.obj.obj (op V))}
    (hP : P.val.obj (op V) = W)
    (hL : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V) = W)
    (z : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    (eqToHom hP).hom (((eqToIso h).hom.val.app (op V)).hom z) = (eqToHom hL).hom z := by
  subst h
  exact congrArg (fun k : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule
      (associatedBigEtaleSite B) (chartScheme A)
        (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V) = W =>
    (eqToHom k).hom z) (proof_irrel hL hP)

/-- The equivalences `chartPushEquiv` and `chartSectionsLinearEquiv` correspond under the equality
of the two modules. -/
theorem chartPushEquiv_eqToIso_apply (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (z : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    chartPushEquiv B S hS X M A V
        (((eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush
          B S hS X M hM A)).hom.val.app (op V)).hom z) =
      chartSectionsLinearEquiv B S hS X M hM A V z :=
  (chartPushEquiv_eq_eqToHom_apply B S hS X M A V _).trans
    ((eqToHom_chartPush_obj_eqToIso_hom_val_app_apply B S hS X M hM A V
        (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A)
        (chartPush_obj B S hS X M A V)
        (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A V) z).trans
      (chartSectionsLinearEquiv_apply B S hS X M hM A V z).symm)

/-! ### The components of the comparison -/

/-- The component of a composite with `chartSchemeModuleIsoRestrictModuleSheaf`, on a section. -/
theorem chartSchemeModuleIsoRestrictModuleSheaf_hom_comp_val_app_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (b : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X M hM A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶ chartPush B S hS X M A)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom ≫ b).val.app (op V)).hom x =
      (b.val.app (op V)).hom
        (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom.val.app (op V)).hom x) :=
  DCAG.SheafOfModules.comp_val_app_hom_apply
    (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom b (op V) x

/-- The component of `chartSchemeModuleIsoChartPush` on a section, as a composite. -/
theorem chartSchemeModuleIsoChartPush_hom_val_app_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    ((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x =
      ((eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush
          B S hS X M hM A)).hom.val.app (op V)).hom
        (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom x) :=
  (congrArg
      (fun k : (chartSchemeModule B S hS X M hM A :
            SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶ chartPush B S hS X M A =>
        (k.val.app (op V)).hom x)
      (chartSchemeModuleIsoChartPush_hom B S hS X M hM A)).trans
    ((chartSchemeModuleIsoRestrictModuleSheaf_hom_comp_val_app_apply B S hS X M hM A V _ x).trans
      (congrArg
        (fun y ↦ ((eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush
            B S hS X M hM A)).hom.val.app (op V)).hom y)
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          (chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app B S hS X M hM A V)) x)))

/-- `chartSchemeModuleIsoChartPush` followed by `chartPushEquiv` is
`chartSchemeModuleIsoRestrictModule` followed by `chartSectionsLinearEquiv`, on a section. -/
theorem chartPushEquiv_chartSchemeModuleIsoChartPush_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    chartPushEquiv B S hS X M A V
        (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x) =
      chartSectionsLinearEquiv B S hS X M hM A V
        (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom x) :=
  (congrArg (fun w : (chartPush B S hS X M A).val.obj (op V) ↦
        chartPushEquiv B S hS X M A V w)
      (chartSchemeModuleIsoChartPush_hom_val_app_apply B S hS X M hM A V x)).trans
    (chartPushEquiv_eqToIso_apply B S hS X M hM A V _)

end AlgebraicGeometry.Space

end
