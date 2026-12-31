/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartAlphaBaseCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartComponentDetermination
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartPushComponentFormula
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartTransitionCompatibility

/-!
# The components of `chartAlpha`

Let `ℐ` be a sheaf of ideals on an algebraic space `X`, `U = X ∖ V(ℐ)`, and `𝒢`, `ℱ` modules on `X`.
Let `φ : Iᵏ · 𝒢|_A ⟶ ℱ|_A` be a morphism on the scheme of an étale chart `A` that extends the one
given by `θ : 𝒢|_U ⟶ ℱ|_U`.  The components of `chartAlpha`, the morphism on the slice at `A` given
by `φ`, at the charts of `U` over `A` are those of `θ`.

## Main results

* `chartAlphaSheaf_val_app_openChartOfComparisonOver_apply`: the components of `chartAlpha` at the
  opens of the scheme of `A`.
* `chartAlphaSheaf_val_app_eq_homOnChart_of_homRestrict`: the components at the charts of `U`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

universe w m v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : CategoryTheory.Sheaf J RingCat.{w}}

/-- An isomorphism of sheaves of modules undoes its inverse on a section. -/
theorem iso_hom_val_app_inv_val_app_apply {M N : _root_.SheafOfModules.{m} R} (e : M ≅ N)
    (Z : Cᵒᵖ) (w : N.val.obj Z) :
    (e.hom.val.app Z).hom ((e.inv.val.app Z).hom w) = w :=
  (comp_val_app_hom_apply e.inv e.hom Z w).symm.trans
    (congrArg (fun k : N ⟶ N ↦ (k.val.app Z).hom w) e.inv_hom_id)

end DCAG.SheafOfModules

namespace DCAG.AlgebraicGeometry.Scheme.Modules

universe u₁

/-- The component of a morphism of modules on a scheme, read on a section. -/
theorem app_apply {T : _root_.AlgebraicGeometry.Scheme.{u₁}}
    {M N : T.Modules} (f : M ⟶ N) (V : T.Opens) (x : Γ(M, V)) :
    f.app V x = (f.val.app (op V)).hom x := rfl

end DCAG.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)

/-! ### The inverse of the chart restriction isomorphism, pinned -/

/-- The two factors of the inverse of `chartSchemeModuleIsoChartPush`. -/
theorem chartSchemeModuleIsoChartPush_inv (A : SmallEtale B S hS X.1) :
    (chartSchemeModuleIsoChartPush B S hS X M hM A).inv =
      (eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A)).inv ≫
        (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv :=
  (congrArg Iso.inv (chartSchemeModuleIsoChartPush_eq B S hS X M hM A)).trans
    (Iso.trans_inv _ _)

/-- The inverse of `chartSchemeModuleIsoChartPush` followed by its first factor is the second
factor. -/
theorem chartSchemeModuleIsoChartPush_inv_comp_hom (A : SmallEtale B S hS X.1) :
    (chartSchemeModuleIsoChartPush B S hS X M hM A).inv ≫
        (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom =
      (eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A)).inv := by
  rw [chartSchemeModuleIsoChartPush_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### Half-specialised component lemmas -/

/-- The component of a composite whose second factor is `chartSchemeModuleIsoRestrictModuleSheaf`,
on a section. -/
theorem comp_chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    {Q : SheafOfModules.{u} (chartScheme A).ringCatSheaf}
    (a : Q ⟶ chartSchemeModule B S hS X M hM A) (x : Q.val.obj (op V)) :
    ((a ≫ (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom).val.app (op V)).hom x =
      ((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom.val.app (op V)).hom
        ((a.val.app (op V)).hom x) :=
  DCAG.SheafOfModules.comp_val_app_hom_apply a
    (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom (op V) x

/-- A composite whose second factor is the inverse of a transport of the chart restriction along an
equality of sheaves of modules, read on a section. -/
theorem comp_eqToIso_inv_val_app_apply (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    {P : SheafOfModules.{u} (chartScheme A).ringCatSheaf}
    (h : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X M hM A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) = P)
    {Q : SheafOfModules.{u} (chartScheme A).ringCatSheaf} (a : Q ⟶ P) (x : Q.val.obj (op V)) :
    ((a ≫ (eqToIso h).inv).val.app (op V)).hom x =
      ((eqToIso h).inv.val.app (op V)).hom ((a.val.app (op V)).hom x) :=
  DCAG.SheafOfModules.comp_val_app_hom_apply a (eqToIso h).inv (op V) x

/-- A composite whose first factor is the forward map of `chartSchemeModuleIsoChartPush`, read on a
section.  The second factor and its target are variables. -/
theorem chartSchemeModuleIsoChartPush_hom_comp_val_app_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) {P : AlgebraicGeometry.Scheme.Modules (chartScheme A)}
    (b : chartPush B S hS X M A ⟶ P)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ b).val.app (op V)).hom x =
      (b.val.app (op V)).hom
        (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x) :=
  DCAG.SheafOfModules.comp_val_app_hom_apply
    (chartSchemeModuleIsoChartPush B S hS X M hM A).hom b (op V) x

/-- A transport of the chart restriction along an equality of sheaves of modules, read backwards on
a section and followed by a sections identification of the source, is a sections identification of
the target. -/
theorem eqToHom_eqToIso_inv_val_app_apply (A : SmallEtale B S hS X.1)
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
    (z : P.val.obj (op V)) :
    (eqToHom hL).hom (((eqToIso h).inv.val.app (op V)).hom z) = (eqToHom hP).hom z := by
  subst h
  exact congrArg (fun k : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule
      (associatedBigEtaleSite B) (chartScheme A)
        (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V) = W =>
    (eqToHom k).hom z) (proof_irrel hL hP)

/-- The equivalences `chartSectionsLinearEquiv` and `chartPushEquiv` correspond under the inverse of
the equality of the two modules. -/
theorem chartSectionsLinearEquiv_eqToIso_inv_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) (z : (chartPush B S hS X M A).val.obj (op V)) :
    chartSectionsLinearEquiv B S hS X M hM A V
        (((eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush
          B S hS X M hM A)).inv.val.app (op V)).hom z) =
      chartPushEquiv B S hS X M A V z :=
  (chartSectionsLinearEquiv_apply B S hS X M hM A V _).trans
    ((eqToHom_eqToIso_inv_val_app_apply B S hS X M hM A V
        (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A)
        (chartPush_obj B S hS X M A V)
        (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A V) z).trans
      (chartPushEquiv_eq_eqToHom_apply B S hS X M A V z).symm)

/-! ### The component of a conjugated morphism -/

/-- A composite with the inverse of `chartSchemeModuleIsoChartPush` and its first factor. -/
theorem comp_chartSchemeModuleIsoChartPush_inv_comp_hom (A : SmallEtale B S hS X.1)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartPush B S hS X N A) :
    (ψ ≫ (chartSchemeModuleIsoChartPush B S hS X N hN A).inv) ≫
        (chartSchemeModuleIsoRestrictModuleSheaf B S hS X N hN A).hom =
      ψ ≫ (eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X N hN A)).inv := by
  rw [Category.assoc, chartSchemeModuleIsoChartPush_inv_comp_hom]

/-- The conjugate of a morphism by `chartSchemeModuleIsoChartPush`, followed by the first factor for
the target. -/
theorem comp_chartSchemeModuleIsoRestrictModuleSheaf_hom_eq (A : SmallEtale B S hS X.1)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartPush B S hS X N A)
    (β : (chartSchemeModule B S hS X M hM A :
        SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartSchemeModule B S hS X N hN A)
    (hβ : β = (chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
      (chartSchemeModuleIsoChartPush B S hS X N hN A).inv) :
    β ≫ (chartSchemeModuleIsoRestrictModuleSheaf B S hS X N hN A).hom =
      (chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
        (eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X N hN A)).inv := by
  subst hβ
  rw [Category.assoc, comp_chartSchemeModuleIsoChartPush_inv_comp_hom]

/-- `comp_chartSchemeModuleIsoRestrictModuleSheaf_hom_eq` on a section. -/
theorem chartSchemeModuleIsoRestrictModuleSheaf_hom_comp_val_app_conj_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartPush B S hS X N A)
    (β : (chartSchemeModule B S hS X M hM A :
        SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartSchemeModule B S hS X N hN A)
    (hβ : β = (chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
      (chartSchemeModuleIsoChartPush B S hS X N hN A).inv)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    ((β ≫ (chartSchemeModuleIsoRestrictModuleSheaf B S hS X N hN A).hom).val.app (op V)).hom x =
      (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
          (eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush
            B S hS X N hN A)).inv).val.app (op V)).hom x :=
  congrArg
    (fun m : (chartSchemeModule B S hS X M hM A :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
        ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X N hN A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) => (m.val.app (op V)).hom x)
    (comp_chartSchemeModuleIsoRestrictModuleSheaf_hom_eq B S hS X M N hM hN A ψ β hβ)

/-- The component of `chartSchemeModuleIsoChartPush` followed by a morphism and an equality of
modules, on a section. -/
theorem chartSchemeModuleIsoChartPush_hom_comp_eqToIso_inv_val_app_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    {P : SheafOfModules.{u} (chartScheme A).ringCatSheaf}
    (h : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X N hN A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) = P)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶ P)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
          (eqToIso h).inv).val.app (op V)).hom x =
      ((eqToIso h).inv.val.app (op V)).hom
        ((ψ.val.app (op V)).hom
          (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x)) :=
  (chartSchemeModuleIsoChartPush_hom_comp_val_app_apply B S hS X M hM A V
      (ψ ≫ (eqToIso h).inv) x).trans
    (comp_eqToIso_inv_val_app_apply B S hS X N hN A V h ψ _)

/-- The component of the conjugate of a morphism by `chartSchemeModuleIsoChartPush`, on a section.
-/
theorem chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app_conj_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartPush B S hS X N A)
    (β : (chartSchemeModule B S hS X M hM A :
        SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartSchemeModule B S hS X N hN A)
    (hβ : β = (chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
      (chartSchemeModuleIsoChartPush B S hS X N hN A).inv)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    ((chartSchemeModuleIsoRestrictModuleSheaf B S hS X N hN A).hom.val.app (op V)).hom
        ((β.val.app (op V)).hom x) =
      ((eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush
            B S hS X N hN A)).inv.val.app (op V)).hom
        ((ψ.val.app (op V)).hom
          (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x)) :=
  (comp_chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app_apply B S hS X N hN A V β x).symm.trans
    ((chartSchemeModuleIsoRestrictModuleSheaf_hom_comp_val_app_conj_apply
        B S hS X M N hM hN A V ψ β hβ x).trans
      (chartSchemeModuleIsoChartPush_hom_comp_eqToIso_inv_val_app_apply B S hS X M N hM hN A V
        (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X N hN A) ψ x))

/-! ### The component of the inverse Hom-set transport at a Zariski open -/

/-- The components of `chartSchemeModuleIsoRestrictModule` and
`chartSchemeModuleIsoRestrictModuleSheaf` agree. -/
theorem chartSchemeModuleIsoRestrictModule_hom_val_app_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) (t : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    ((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom t =
      ((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom.val.app (op V)).hom t :=
  (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app B S hS X M hM A V)) t).symm

/-- `chartSchemeModuleIsoRestrictModuleSheaf` undoes its inverse on a section. -/
theorem chartSchemeModuleIsoRestrictModuleSheaf_hom_inv_val_app_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (s : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    ((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom.val.app (op V)).hom
        (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv.val.app (op V)).hom s) =
      s :=
  DCAG.SheafOfModules.iso_hom_val_app_inv_val_app_apply
    (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A) (op V) s

/-- The equivalence `chartSectionsLinearEquiv` after `chartSchemeModuleIsoRestrictModuleSheaf` and
its inverse. -/
theorem chartSectionsLinearEquiv_isoRestrictSheaf_inv_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens)
    (t : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    chartSectionsLinearEquiv B S hS X M hM A V
        (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom
          (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv.val.app
            (op V)).hom t)) =
      chartSectionsLinearEquiv B S hS X M hM A V t :=
  congrArg (fun z : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V) =>
      chartSectionsLinearEquiv B S hS X M hM A V z)
    ((chartSchemeModuleIsoRestrictModule_hom_val_app_apply B S hS X M hM A V
        (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv.val.app
          (op V)).hom t)).trans
      (chartSchemeModuleIsoRestrictModuleSheaf_hom_inv_val_app_apply B S hS X M hM A V t))

/-- `chartSchemeModuleIsoChartPush` after the inverse of its first factor, on a section. -/
theorem chartSchemeModuleIsoChartPush_hom_val_app_isoRestrictSheaf_inv_apply
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (t : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V))
    (y : (chartPush B S hS X M A).val.obj (op V))
    (ht : chartSectionsLinearEquiv B S hS X M hM A V t = chartPushEquiv B S hS X M A V y) :
    ((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom
        (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv.val.app (op V)).hom t) =
      y :=
  (chartPushEquiv B S hS X M A V).injective
    ((chartPushEquiv_chartSchemeModuleIsoChartPush_apply B S hS X M hM A V
          (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv.val.app
            (op V)).hom t)).trans
      ((chartSectionsLinearEquiv_isoRestrictSheaf_inv_apply B S hS X M hM A V t).trans ht))

/-- The components of the morphism on the slice that belongs to the conjugate of a morphism between
`chartPush`. -/
theorem chartSchemeModuleHomEquiv_symm_val_app_conj_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartPush B S hS X N A)
    (β : (chartSchemeModule B S hS X M hM A :
        SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartSchemeModule B S hS X N hN A)
    (hβ : β = (chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
      (chartSchemeModuleIsoChartPush B S hS X N hN A).inv)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    (((chartSchemeModuleHomEquiv B S hS X M N hM hN A).symm β).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom
        (chartSectionsLinearEquiv B S hS X M hM A V
          (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom x)) =
      chartPushEquiv B S hS X N A V
        ((ψ.val.app (op V)).hom
          (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x)) :=
  (chartSectionsLinearEquiv_chartSchemeModuleHomEquiv_symm_apply B S hS X M N hM hN A β V x).trans
    ((congrArg
        (fun z : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X N hN A)).val.obj (op V) =>
          chartSectionsLinearEquiv B S hS X N hN A V z)
        ((chartSchemeModuleIsoRestrictModule_hom_val_app_apply B S hS X N hN A V
            ((β.val.app (op V)).hom x)).trans
          (chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app_conj_apply
            B S hS X M N hM hN A V ψ β hβ x))).trans
      (chartSectionsLinearEquiv_eqToIso_inv_apply B S hS X N hN A V
        ((ψ.val.app (op V)).hom
          (((chartSchemeModuleIsoChartPush B S hS X M hM A).hom.val.app (op V)).hom x))))

/-- The components of the morphism on the slice that belongs to the conjugate of a morphism between
`chartPush`, at an arbitrary section. -/
theorem chartSchemeModuleHomEquiv_symm_val_app_conj_apply' (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens)
    (ψ : (chartPush B S hS X M A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartPush B S hS X N A)
    (β : (chartSchemeModule B S hS X M hM A :
        SheafOfModules.{u} (chartScheme A).ringCatSheaf) ⟶
      chartSchemeModule B S hS X N hN A)
    (hβ : β = (chartSchemeModuleIsoChartPush B S hS X M hM A).hom ≫ ψ ≫
      (chartSchemeModuleIsoChartPush B S hS X N hN A).inv)
    (y : (chartPush B S hS X M A).val.obj (op V)) :
    (((chartSchemeModuleHomEquiv B S hS X M N hM hN A).symm β).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom
        (chartPushEquiv B S hS X M A V y) =
      chartPushEquiv B S hS X N A V ((ψ.val.app (op V)).hom y) := by
  obtain ⟨t, ht⟩ := (chartSectionsLinearEquiv B S hS X M hM A V).surjective
    (chartPushEquiv B S hS X M A V y)
  refine Eq.trans (congrArg
    (fun v : (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
        (M.val.obj (op (openChartOfComparison B S hS X A V))) =>
      (((chartSchemeModuleHomEquiv B S hS X M N hM hN A).symm β).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom v)
    (((chartSectionsLinearEquiv_isoRestrictSheaf_inv_apply B S hS X M hM A V t).trans
      ht).symm)) ?_
  refine Eq.trans (chartSchemeModuleHomEquiv_symm_val_app_conj_apply B S hS X M N hM hN A V ψ β hβ
    (((chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).inv.val.app (op V)).hom t)) ?_
  exact congrArg
    (fun v : (chartPush B S hS X M A).val.obj (op V) ↦
      chartPushEquiv B S hS X N A V ((ψ.val.app (op V)).hom v))
    (chartSchemeModuleIsoChartPush_hom_val_app_isoRestrictSheaf_inv_apply
      B S hS X M hM A V t y ht)

/-! ### The extension of a morphism off the support, on the sections over a chart -/

section ChartAlpha

variable (I : IdealSheaves B S hS X.1 X.2)
    (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G F : Modules.{u, u} B S hS X.1 X.2)

/-- The chart restriction of the inclusion `ℐᵏ𝒢 ⟶ 𝒢`, read through the sections identifications, is
that inclusion on the sections over the étale chart which the open cuts out. -/
theorem chartPushEquiv_chartPushι_apply (A : SmallEtale B S hS X.1) (k : ℕ)
    (V : (chartScheme A).Opens)
    (y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V)) :
    chartPushEquiv B S hS X G A V (((chartPushι B S hS X I G A k).val.app (op V)).hom y) =
      ((idealPowModuleι I k G).val.app
        (op (openChartOfComparison B S hS X A V))).hom
          (chartPushEquiv B S hS X (idealPowModule I k G) A V y) := rfl

/-- The factorization of the chart restriction of `ℐᵏ𝒢 ⟶ 𝒢` through `Iᵏ` times the chart restriction
of `𝒢`, read on a section: it is that chart restriction, with the membership witness attached. -/
theorem chartPushFactor_val_app_apply (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ)
    (V : (chartScheme A).Opens)
    (y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V)) :
    ((chartPushFactor B S hS X I hIc G hIq hGq A k).val.app (op V)).hom y =
      ⟨((chartPushι B S hS X I G A k).val.app (op V)).hom y,
        chartPushι_app_mem B S hS X I hIc G hIq hGq A k (op V) y⟩ := rfl

/-- A composite whose first factor is the factorization of the chart restriction of `ℐᵏ𝒢 ⟶ 𝒢`, read
on a section.  The second factor and its target are variables. -/
theorem chartPushFactor_comp_val_app_apply (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ)
    (V : (chartScheme A).Opens)
    {P : AlgebraicGeometry.Scheme.Modules (chartScheme A)}
    (b : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶ P)
    (y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V)) :
    (((chartPushFactor B S hS X I hIc G hIq hGq A k) ≫ b).val.app (op V)).hom y =
      (b.val.app (op V)).hom
        (((chartPushFactor B S hS X I hIc G hIq hGq A k).val.app (op V)).hom y) :=
  DCAG.SheafOfModules.comp_val_app_hom_apply
    (chartPushFactor B S hS X I hIc G hIq hGq A k) b (op V) y

/-- The composite out of which `chartAlpha` is built, reassociated so that the factorization and the
morphism on the chart's scheme form a single factor. -/
theorem chartAlphaComposite_assoc
    (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G)
          (isQuasicoherentOnSite_idealPowModule B S hS X I G hNo hIq hG k) A).hom ≫
        chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k ≫ φ ≫
          (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv =
      (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G)
          (isQuasicoherentOnSite_idealPowModule B S hS X I G hNo hIq hG k) A).hom ≫
        (chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k ≫ φ) ≫
          (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv :=
  congrArg
    (fun m : chartPush B S hS X (idealPowModule I k G) A ⟶
        chartSchemeModule B S hS X F hFq A =>
      (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G)
          (isQuasicoherentOnSite_idealPowModule B S hS X I G hNo hIq hG k) A).hom ≫ m)
    (Category.assoc (chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k) φ
      (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv).symm

/-- The component of `chartAlpha` at the object of the slice which a Zariski open of the chart's
scheme cuts out.  It is `φ` on the sections over that open, precomposed with the factorization of
the chart restriction of `ℐᵏ𝒢 ⟶ 𝒢`. -/
theorem chartAlphaSheaf_val_app_openChartOfComparisonOver_apply (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (V : (chartScheme A).Opens)
    (y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V)) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom
        (chartPushEquiv B S hS X (idealPowModule I k G) A V y) =
      chartPushEquiv B S hS X F A V
        ((φ.val.app (op V)).hom
          (((chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k).val.app
            (op V)).hom y)) :=
  (chartSchemeModuleHomEquiv_symm_val_app_conj_apply' B S hS X (idealPowModule I k G) F
      (isQuasicoherentOnSite_idealPowModule B S hS X I G hNo hIq hG k) hFq A V
      (chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k ≫ φ) _
      (chartAlphaComposite_assoc B S hS X I hIc G F hNo hIq hFq hG A k φ) y).trans
    (congrArg
      (fun v : (chartPush B S hS X F A).val.obj (op V) ↦ chartPushEquiv B S hS X F A V v)
      (chartPushFactor_comp_val_app_apply B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k V
        φ y))

variable (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
  (restrictToIdealComplement B S hS X I).obj F)

/-- Let `φ` be a morphism from `Iᵏ` times the restriction of `𝒢` to the scheme of a chart to the
restriction of `ℱ`, and let `φ` extend the restriction of `θ`, which is defined off the support of
`ℐ` ([Stacks, Tag 01YB] gives such a `φ`). On a section of the restriction of `ℐᵏ𝒢` over a Zariski
open off the support, `φ` is the transport of `θ`. -/
theorem phi_val_app_chartPushFactor_apply
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl : (chartScheme A).Opens))
    (y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V)) :
    (φ.val.app (op V)).hom
        (((chartPushFactor B S hS X I hIc G hIq hGq A k).val.app (op V)).hom y) =
      (chartTheta B S hS X I hIc G F θ A V hV).hom
        (((chartPushι B S hS X I G A k).val.app (op V)).hom y) :=
  have h1 := chartPushFactor_val_app_apply B S hS X I hIc G hIq hGq A k V y
  (congrArg
      (fun v : Γ(DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
          (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A), V) =>
        (φ.val.app (op V)).hom v) h1).trans
    ((DCAG.AlgebraicGeometry.Scheme.Modules.app_apply φ V _).symm.trans
      ((DCAG.AlgebraicGeometry.IdealPowerColimit.overApp_homRestrict
            (idealSheafDataOfChart B S hS X I hIc A)
            (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
              (idealSheafDataOfChart B S hS X I hIc A)) φ hV
            (((chartPushι B S hS X I G A k).val.app (op V)).hom y)).symm.trans
        ((congrArg
            (fun ω : (chartPush B S hS X G A).over
                  ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
                    (chartScheme A).Opens) ⟶
                (chartPush B S hS X F A).over
                  ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
                    (chartScheme A).Opens) =>
              DCAG.AlgebraicGeometry.IdealPowerColimit.overApp ω hV
                (((chartPushι B S hS X I G A k).val.app (op V)).hom y)) hφ).trans
          (overApp_chartThetaOver B S hS X I hIc G F θ A hV
            (((chartPushι B S hS X I G A k).val.app (op V)).hom y)))))

/-- The component of `chartAlpha` at an open that misses the support is `ℐᵏ𝒢 ⟶ 𝒢` followed by `θ`,
on a section of `chartPush`. -/
theorem chartAlphaSheaf_val_app_eq_homOnChart (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl : (chartScheme A).Opens))
    (hpc : pc B S hS X I (idealComplementChart B S hS X I hIc A V hV) =
      openChartOfComparison B S hS X A V)
    (y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V)) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom
        (chartPushEquiv B S hS X (idealPowModule I k G) A V y) =
      (homOnChart B S hS X I G F θ hpc).hom
        (((idealPowModuleι I k G).val.app (op (openChartOfComparison B S hS X A V))).hom
          (chartPushEquiv B S hS X (idealPowModule I k G) A V y)) :=
  have hg : ((chartPushι B S hS X I G A k).val.app (op V)).hom y =
      ((idealPowModuleι I k G).val.app (op (openChartOfComparison B S hS X A V))).hom
        (chartPushEquiv B S hS X (idealPowModule I k G) A V y) :=
    (chartPushEquiv_apply B S hS X G A V
        (((chartPushι B S hS X I G A k).val.app (op V)).hom y)).symm.trans
      (chartPushEquiv_chartPushι_apply B S hS X I G A k V y)
  (chartAlphaSheaf_val_app_openChartOfComparisonOver_apply B S hS X I hIc G F hNo hIq hFq
        hG A k φ V y).trans
    ((chartPushEquiv_apply B S hS X F A V _).trans
      ((phi_val_app_chartPushFactor_apply B S hS X I hIc G F θ hIq
            hG.toIsQuasicoherentOnSite A k φ hφ V hV y).trans
        ((chartTheta_apply B S hS X I hIc G F θ A V hV
            (((chartPushι B S hS X I G A k).val.app (op V)).hom y)).trans
          (congrArg
            (fun v : (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
                (G.val.obj (op (openChartOfComparison B S hS X A V))) =>
              (homOnChart B S hS X I G F θ hpc).hom v) hg))))

/-- The component of `chartAlpha` at an open that misses the support is `ℐᵏ𝒢 ⟶ 𝒢` followed by `θ`.
-/
theorem chartAlphaSheaf_val_app_eq_homOnChart' (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl : (chartScheme A).Opens))
    (hpc : pc B S hS X I (idealComplementChart B S hS X I hIc A V hV) =
      openChartOfComparison B S hS X A V)
    (w : (idealPowModule I k G).val.obj (op (openChartOfComparison B S hS X A V))) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom w =
      (homOnChart B S hS X I G F θ hpc).hom
        (((idealPowModuleι I k G).val.app (op (openChartOfComparison B S hS X A V))).hom w) := by
  obtain ⟨y, hy⟩ := (chartPushEquiv B S hS X (idealPowModule I k G) A V).surjective w
  subst hy
  exact chartAlphaSheaf_val_app_eq_homOnChart B S hS X I hIc G F θ hNo hIq hFq hG A k φ hφ
    V hV hpc y

/-- The components of a morphism on the slice at two equal objects. -/
theorem val_app_eq_homOnChart_of_over_eq (k : ℕ) (A : SmallEtale B S hS X.1)
    (α : (asStructureSheafModule B S hS X (idealPowModule I k G)).over A ⟶
      (asStructureSheafModule B S hS X F).over A)
    (V : (chartScheme A).Opens)
    {P : SmallEtale B S hS (idealComplement B S hS X I).1}
    (ZO : CategoryTheory.Over A) (hZ : openChartOfComparisonOver B S hS X A V = ZO)
    (hpc : pc B S hS X I P = ZO.left)
    (hb : ∀ (hpc' : pc B S hS X I P = (openChartOfComparisonOver B S hS X A V).left)
        (w : (idealPowModule I k G).val.obj
          (op (openChartOfComparisonOver B S hS X A V).left)),
        (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom w =
          (homOnChart B S hS X I G F θ hpc').hom
            (((idealPowModuleι I k G).val.app
              (op (openChartOfComparisonOver B S hS X A V).left)).hom w))
    (y : (idealPowModule I k G).val.obj (op ZO.left)) :
    (α.val.app (op ZO)).hom y =
      (homOnChart B S hS X I G F θ hpc).hom
        (((idealPowModuleι I k G).val.app (op ZO.left)).hom y) := by
  subst hZ
  exact hb hpc y

/-- The component of `chartAlpha` at the chart of an open that misses the support, for the inclusion
of the open. -/
theorem chartAlphaSheaf_val_app_openChartInclusion_eq_complementHomOnChart
    (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl : (chartScheme A).Opens))
    (y : (idealPowModule I k G).val.obj (op (openChart B S hS X.1 A V))) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
          (op (Over.mk (openChartInclusion B S hS X.1 A V)))).hom y =
      (complementHomOnChart B S hS X I G F θ hIc A V hV).hom
        (((idealPowModuleι I k G).val.app (op (openChart B S hS X.1 A V))).hom y) :=
  val_app_eq_homOnChart_of_over_eq B S hS X I G F θ k A
    (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ) V
    (Over.mk (openChartInclusion B S hS X.1 A V))
    (openChartOfComparisonOver_eq B S hS X A V)
    (pc_idealComplementChart B S hS X I hIc A V hV)
    (fun hpc' w ↦
      chartAlphaSheaf_val_app_eq_homOnChart' B S hS X I hIc G F θ hNo hIq hFq hG A k φ hφ
        V hV hpc' w)
    y

/-- Let `φ` extend the morphism given by `θ`.  For every chart `Z` of `U` and every `h : Z ⟶ A` the
component of `chartAlpha` at `h` is `ℐᵏ𝒢 ⟶ 𝒢` followed by the component of `θ` at `Z`. -/
theorem chartAlphaSheaf_val_app_eq_homOnChart_of_homRestrict (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Z : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Z) (h : Z ⟶ A)
    (y : (idealPowModule I k G).val.obj (op Z)) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
        (op (Over.mk h))).hom y =
      (homOnChart B S hS X I G F θ hP).hom
        (((idealPowModuleι I k G).val.app (op Z)).hom y) :=
  chartAlpha_val_app_eq_homOnChart B S hS X I hIc G F θ hNo hIq hFq hG A k φ
    (fun V hV y ↦
      chartAlphaSheaf_val_app_openChartInclusion_eq_complementHomOnChart
        B S hS X I hIc G F θ hNo hIq hFq hG A k φ hφ V hV y)
    hP h y

end ChartAlpha

end AlgebraicGeometry.Space

end
