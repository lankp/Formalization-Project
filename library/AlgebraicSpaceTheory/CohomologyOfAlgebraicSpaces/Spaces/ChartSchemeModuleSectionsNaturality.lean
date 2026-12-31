/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleSectionsNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleFunctorial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSemilinear

/-!
# The sections of the restriction to a chart are natural in the module

For a quasi-coherent module on an algebraic space `X` and an étale chart `A`, the sections of its
restriction to the scheme of `A` over an open `W` are its sections over the étale chart of `W`.
This identification is natural in the module.

## Main results

* `chartSectionsLinearEquiv_naturality_apply`: the naturality.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DX, 04M0, 07UM
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace DCAG.SheafOfModules

universe w m v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {C₄ : Type u₄} [Category.{v₄} C₄]
  {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
  {F₁ : C₀ ⥤ C₁} {F₂ : C₁ ⥤ C₂} {F₃ : C₂ ⥤ C₃} {F₄ : C₃ ⥤ C₄}
  [inst₁ : F₁.IsContinuous J₀ J₁] [inst₂ : F₂.IsContinuous J₁ J₂]
  [inst₃ : F₃.IsContinuous J₂ J₃] [inst₄ : F₄.IsContinuous J₃ J₄]
  {R₀ : CategoryTheory.Sheaf J₀ RingCat.{w}} {R₁ : CategoryTheory.Sheaf J₁ RingCat.{w}}
  {R₂ : CategoryTheory.Sheaf J₂ RingCat.{w}} {R₃ : CategoryTheory.Sheaf J₃ RingCat.{w}}
  {R₄ : CategoryTheory.Sheaf J₄ RingCat.{w}}
  (φ₁ : R₀ ⟶ (F₁.sheafPushforwardContinuous RingCat.{w} J₀ J₁).obj R₁)
  (φ₂ : R₁ ⟶ (F₂.sheafPushforwardContinuous RingCat.{w} J₁ J₂).obj R₂)
  (φ₃ : R₂ ⟶ (F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃)
  (φ₄ : R₃ ⟶ (F₄.sheafPushforwardContinuous RingCat.{w} J₃ J₄).obj R₄)

/-- The identification of the sections of a fourfold direct image of modules with sections of the
module is natural in the module. -/
theorem pushforward_four_map_val_app {M N : _root_.SheafOfModules.{m} R₄} (f : M ⟶ N) (A : C₀)
    (k : (_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m} φ₃).obj
            ((_root_.SheafOfModules.pushforward.{m} φ₄).obj M)) ⟶
        (_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m} φ₃).obj
            ((_root_.SheafOfModules.pushforward.{m} φ₄).obj N)))
    (hk : k = (_root_.SheafOfModules.pushforward.{m} φ₂).map
      ((_root_.SheafOfModules.pushforward.{m} φ₃).map
        ((_root_.SheafOfModules.pushforward.{m} φ₄).map f)))
    (P : C₄) (hP : F₄.obj (F₃.obj (F₂.obj (F₁.obj A))) = P)
    (g : R₀.obj.obj (op A) →+* R₄.obj.obj (op P))
    (hg : g = hP ▸ ((φ₄.hom.app (op (F₃.obj (F₂.obj (F₁.obj A))))).hom.comp
      ((φ₃.hom.app (op (F₂.obj (F₁.obj A)))).hom.comp
        ((φ₂.hom.app (op (F₁.obj A))).hom.comp (φ₁.hom.app (op A)).hom))))
    (hM : ((_root_.SheafOfModules.pushforward.{m} φ₁).obj
        ((_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m} φ₃).obj
            ((_root_.SheafOfModules.pushforward.{m} φ₄).obj M)))).val.obj (op A) =
      (ModuleCat.restrictScalars g).obj (M.val.obj (op P)))
    (hN : ((_root_.SheafOfModules.pushforward.{m} φ₁).obj
        ((_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m} φ₃).obj
            ((_root_.SheafOfModules.pushforward.{m} φ₄).obj N)))).val.obj (op A) =
      (ModuleCat.restrictScalars g).obj (N.val.obj (op P))) :
    ((_root_.SheafOfModules.pushforward.{m} φ₁).map k).val.app (op A) ≫ eqToHom hN =
      eqToHom hM ≫ (ModuleCat.restrictScalars g).map (f.val.app (op P)) := by
  subst hP
  subst hk
  subst hg
  rfl

end DCAG.SheafOfModules

namespace DCAG.ModuleCat

universe v w

/-- The linear equivalence of an equality of modules, on an element. -/
theorem eqToIso_toLinearEquiv_apply {R : RingCat.{w}} {U V : _root_.ModuleCat.{v} ↑R}
    (h : U = V) (y : U) : (eqToIso h).toLinearEquiv y = (eqToHom h).hom y := rfl

/-- A composite of morphisms of modules, applied to an element. -/
theorem comp_hom_apply {R : RingCat.{w}} {U V V' : _root_.ModuleCat.{v} ↑R} (f : U ⟶ V)
    (g : V ⟶ V') (x : U) : (f ≫ g).hom x = g.hom (f.hom x) := rfl

/-- An equality of modules followed by the restriction of scalars of a morphism, on an element. -/
theorem eqToHom_comp_restrictScalars_map_hom_apply {R R' : RingCat.{w}} (g : ↑R →+* ↑R')
    {U : _root_.ModuleCat.{v} ↑R} {U' V' : _root_.ModuleCat.{v} ↑R'}
    (h : U = (_root_.ModuleCat.restrictScalars g).obj U') (β : U' ⟶ V') (x : U) :
    (eqToHom h ≫ (_root_.ModuleCat.restrictScalars g).map β).hom x = β.hom ((eqToHom h).hom x) :=
  rfl

end DCAG.ModuleCat

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Restriction to a chart as four direct images -/

/-- The restriction of a morphism to the small étale site of a chart's scheme is its image under
four direct images. -/
theorem chartSchemeEtaleModuleFunctor_map_eq_pushforward (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q) :
    (chartSchemeEtaleModuleFunctor B S hS X A).map φ =
      (SheafOfModules.pushforward.{u} (DCAG.SheafOfModules.reindexBackSharp
          (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
          (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
          (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))).map
        ((@SheafOfModules.pushforward _ _ _ _
            (SmallEtale.topology B S hS (chartSpace B S hS X A).1)
            ((SmallEtale.topology B S hS X.1).over A)
            (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor
            (chartStructureRingSheaf B S hS X A)
            ((structureRingSheaf B S hS X).over A)
            (isContinuous_chartLocalization_chartSpace B S hS X A)
            (𝟙 _)).map
          ((@SheafOfModules.pushforward _ _ _ _
              ((SmallEtale.topology B S hS X.1).over A)
              (SmallEtale.topology B S hS X.1)
              (CategoryTheory.Over.forget A)
              ((structureRingSheaf B S hS X).over A)
              (structureRingSheaf B S hS X)
              inferInstance
              (𝟙 _)).map φ.hom)) := rfl

/-! ### Naturality of the chart sections identification -/

/-- The identification of the sections of the restriction to a chart over an open `W` of the chart's
scheme with sections over the étale chart of `W` is natural in the module. -/
theorem chartSectionsLinearEquiv_naturality (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q)
    (W : (chartScheme A).Opens) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
            (chartScheme A) (chartFppfObject B S hS X A).left.property).map
          ((chartSchemeEtaleModuleFunctor B S hS X A).map φ)).val.app (op W) ≫
        eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X Q.obj
          Q.property A W) =
      eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X P.obj
          P.property A W) ≫
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A W)).map
          (φ.hom.val.app (op (openChartOfComparison B S hS X A W))) :=
  DCAG.SheafOfModules.pushforward_four_map_val_app
    (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property)
    (DCAG.SheafOfModules.reindexBackSharp
      (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
      (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))
    (J₂ := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
    (C₃ := CategoryTheory.Over A)
    (J₃ := (SmallEtale.topology B S hS X.1).over A)
    (F₃ := (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor)
    (R₃ := (structureRingSheaf B S hS X).over A)
    (inst₃ := isContinuous_chartLocalization_chartSpace B S hS X A)
    (φ₃ := 𝟙 _)
    (C₄ := SmallEtale B S hS X.1)
    (J₄ := SmallEtale.topology B S hS X.1)
    (F₄ := CategoryTheory.Over.forget A)
    (R₄ := structureRingSheaf B S hS X)
    (φ₄ := 𝟙 _)
    (f := φ.hom) (A := W)
    (k := (chartSchemeEtaleModuleFunctor B S hS X A).map φ)
    (hk := chartSchemeEtaleModuleFunctor_map_eq_pushforward B S hS X A φ)
    (P := openChartOfComparison B S hS X A W) (hP := rfl)
    (g := chartSectionsRingHom B S hS X A W) (hg := rfl)
    (hM := restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X P.obj P.property A W)
    (hN := restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X Q.obj Q.property A W)

/-- The chart restriction of a morphism of quasi-coherent `𝒪_X`-modules, on sections over a Zariski
open of the chart's scheme. -/
noncomputable def chartSectionsMap (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q)
    (W : (chartScheme A).Opens) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X P.obj P.property A)).val.obj (op W) ⟶
      ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X Q.obj Q.property A)).val.obj (op W) :=
  ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property).map
    ((chartSchemeEtaleModuleFunctor B S hS X A).map φ)).val.app (op W)

/-- `chartSectionsLinearEquiv_naturality` for `chartSectionsMap`. -/
theorem chartSectionsMap_naturality (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q)
    (W : (chartScheme A).Opens) :
    chartSectionsMap B S hS X A φ W ≫
        eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X Q.obj
          Q.property A W) =
      eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X P.obj
          P.property A W) ≫
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A W)).map
          (φ.hom.val.app (op (openChartOfComparison B S hS X A W))) :=
  chartSectionsLinearEquiv_naturality B S hS X A φ W

/-- The first composite of `chartSectionsMap_naturality`, on a section. -/
theorem chartSectionsMap_comp_eqToHom_apply (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q)
    (W : (chartScheme A).Opens)
    (x : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X P.obj P.property A)).val.obj (op W)) :
    (chartSectionsMap B S hS X A φ W ≫
        eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X Q.obj
          Q.property A W)).hom x =
      (eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X Q.obj
        Q.property A W)).hom ((chartSectionsMap B S hS X A φ W).hom x) :=
  DCAG.ModuleCat.comp_hom_apply _ _ x

/-- The second composite of `chartSectionsMap_naturality`, on a section. -/
theorem eqToHom_comp_restrictScalars_map_apply (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q)
    (W : (chartScheme A).Opens)
    (x : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X P.obj P.property A)).val.obj (op W)) :
    (eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X P.obj
          P.property A W) ≫
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A W)).map
          (φ.hom.val.app (op (openChartOfComparison B S hS X A W)))).hom x =
      (φ.hom.val.app (op (openChartOfComparison B S hS X A W))).hom
        ((eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X P.obj
          P.property A W)).hom x) :=
  DCAG.ModuleCat.eqToHom_comp_restrictScalars_map_hom_apply _ _ _ x

/-! ### The linear equivalence on a section -/

variable (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-- The equivalence `chartSectionsLinearEquiv` is that of an equality of modules. -/
theorem chartSectionsLinearEquiv_eq_eqToIso (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    chartSectionsLinearEquiv B S hS X M hM A W =
      (eqToIso (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A W)
        ).toLinearEquiv := rfl

/-- The equivalence `chartSectionsLinearEquiv` on a section, by `eqToIso`. -/
theorem chartSectionsLinearEquiv_apply_eqToIso (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op W)) :
    chartSectionsLinearEquiv B S hS X M hM A W y =
      (eqToIso (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A W)
        ).toLinearEquiv y :=
  DFunLike.congr_fun (chartSectionsLinearEquiv_eq_eqToIso B S hS X M hM A W) y

/-- The equivalence `chartSectionsLinearEquiv` on a section, by `eqToHom`. -/
theorem chartSectionsLinearEquiv_apply (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op W)) :
    chartSectionsLinearEquiv B S hS X M hM A W y =
      (eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A W)).hom y :=
  (chartSectionsLinearEquiv_apply_eqToIso B S hS X M hM A W y).trans
    (DCAG.ModuleCat.eqToIso_toLinearEquiv_apply
      (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A W) y)

/-! ### Naturality on sections -/

/-- The equivalence `chartSectionsLinearEquiv` is natural in the module, on a section. -/
theorem chartSectionsLinearEquiv_naturality_apply (A : SmallEtale B S hS X.1)
    {P Q : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : P ⟶ Q)
    (W : (chartScheme A).Opens)
    (x : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X P.obj P.property A)).val.obj (op W)) :
    chartSectionsLinearEquiv B S hS X Q.obj Q.property A W
        ((chartSectionsMap B S hS X A φ W).hom x) =
      (φ.hom.val.app (op (openChartOfComparison B S hS X A W))).hom
        (chartSectionsLinearEquiv B S hS X P.obj P.property A W x) :=
  ((chartSectionsLinearEquiv_apply B S hS X Q.obj Q.property A W
        ((chartSectionsMap B S hS X A φ W).hom x)).trans
      ((chartSectionsMap_comp_eqToHom_apply B S hS X A φ W x).symm.trans
        ((DFunLike.congr_fun
            (congrArg ModuleCat.Hom.hom (chartSectionsMap_naturality B S hS X A φ W)) x).trans
          (eqToHom_comp_restrictScalars_map_apply B S hS X A φ W x)))).trans
    (congrArg (φ.hom.val.app (op (openChartOfComparison B S hS X A W))).hom
      (chartSectionsLinearEquiv_apply B S hS X P.obj P.property A W x).symm)

end AlgebraicGeometry.Space

end
