/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartPushTransitionNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartPushComponentFormula
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartSchemeModuleHomEquivComp
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartTransitionCompatibility

/-!
# `chartAlpha` commutes with the inclusions `ℐⁿ𝒢 ⟶ ℐᵏ𝒢`

## Main results

* `chartSchemeModuleIsoChartPush_naturality`: `chartSchemeModuleIsoChartPush` is natural in the
  module.
* `chartAlpha_idealPowSmulMap_comp`: the morphism that `chartAlpha` gives for `Iⁿ · 𝒢|_A ⟶ Iᵏ · 𝒢|_A
  ⟶ ℱ|_A` is the restriction of `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` followed by the one for `Iᵏ · 𝒢|_A ⟶ ℱ|_A`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.CategoryTheory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

/-- Congruence in the third factor of a composite. -/
theorem comp_comp_congr {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) {m m' : Y ⟶ Z} (h : m = m') :
    a ≫ b ≫ m = a ≫ b ≫ m' :=
  congrArg (fun z : Y ⟶ Z ↦ a ≫ b ≫ z) h

/-- Associativity for a composite of four morphisms. -/
theorem comp_assoc₃ {W X Y Z T : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (t : Z ⟶ T) :
    a ≫ b ≫ c ≫ t = (a ≫ b ≫ c) ≫ t :=
  (whisker_eq a (Category.assoc b c t).symm).trans (Category.assoc a (b ≫ c) t).symm

end DCAG.CategoryTheory

namespace DCAG.SheafOfModules

universe w m v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : CategoryTheory.Sheaf J RingCat.{w}}

/-- Two morphisms of sheaves of modules are equal if they agree on all sections. -/
theorem hom_ext_val_app_apply {M N : _root_.SheafOfModules.{m} R} {f g : M ⟶ N}
    (h : ∀ (Z : Cᵒᵖ) (x : M.val.obj Z), (f.val.app Z).hom x = (g.val.app Z).hom x) : f = g :=
  _root_.SheafOfModules.hom_ext
    (_root_.PresheafOfModules.hom_ext fun Z ↦ ModuleCat.hom_ext (LinearMap.ext (h Z)))

/-- Two composites of morphisms of sheaves of modules are equal if they agree on all sections. -/
theorem comp_eq_of_forall_val_app_apply {M N P Q : _root_.SheafOfModules.{m} R}
    (a : M ⟶ N) (b : N ⟶ P) (c : M ⟶ Q) (d : Q ⟶ P)
    (h : ∀ (Z : Cᵒᵖ) (x : M.val.obj Z),
      (b.val.app Z).hom ((a.val.app Z).hom x) = (d.val.app Z).hom ((c.val.app Z).hom x)) :
    a ≫ b = c ≫ d :=
  hom_ext_val_app_apply fun Z x ↦
    (comp_val_app_hom_apply a b Z x).trans
      ((h Z x).trans (comp_val_app_hom_apply c d Z x).symm)

/-- Two composites of morphisms of sheaves of modules are equal if they agree on all sections over
objects of the site. -/
theorem comp_eq_of_forall_val_app_apply_unop {M N P Q : _root_.SheafOfModules.{m} R}
    (a : M ⟶ N) (b : N ⟶ P) (c : M ⟶ Q) (d : Q ⟶ P)
    (h : ∀ (Y : C) (x : M.val.obj (op Y)),
      (b.val.app (op Y)).hom ((a.val.app (op Y)).hom x) =
        (d.val.app (op Y)).hom ((c.val.app (op Y)).hom x)) :
    a ≫ b = c ≫ d :=
  comp_eq_of_forall_val_app_apply a b c d fun Z x ↦ h Z.unop x

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The direct image of a morphism of `𝒪_X`-modules, read on the sections over a Zariski open of a
chart's scheme. -/
theorem chartPushEquiv_pushforward_map_apply
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X)) (f : M ⟶ N)
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (y : (chartPush B S hS X M A).val.obj (op V)) :
    chartPushEquiv B S hS X N A V
        ((((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map f).val.app
          (op V)).hom y) =
      (f.val.app (op (openChartOfComparison B S hS X A V))).hom
        (chartPushEquiv B S hS X M A V y) := rfl

/-- The naturality of the chart transport isomorphism, read on a section.  This is
`chartSchemeModuleIsoRestrictModule_naturality` — an equality of morphisms of sheaves — evaluated at
a Zariski open of the chart's scheme and a section there. -/
theorem chartSchemeModuleIsoRestrictModule_naturality_val_app_apply (A : SmallEtale B S hS X.1)
    {M' L' : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (u : M' ⟶ L')
    (V : (chartScheme A).Opens)
    (x : (chartSchemeModule B S hS X M'.obj M'.property A).val.obj (op V)) :
    ((chartSchemeModuleIsoRestrictModule B S hS X L'.obj L'.property A).hom.val.app (op V)).hom
        ((((chartSchemeModuleFunctor B S hS X A).map u).val.app (op V)).hom x) =
      (chartSectionsMap B S hS X A u V).hom
        (((chartSchemeModuleIsoRestrictModule B S hS X M'.obj M'.property A).hom.val.app
          (op V)).hom x) :=
  (DCAG.SheafOfModules.comp_val_app_hom_apply ((chartSchemeModuleFunctor B S hS X A).map u)
        (chartSchemeModuleIsoRestrictModule B S hS X L'.obj L'.property A).hom
        (op V) x).symm.trans
    ((congrArg
        (fun m : chartSchemeModule B S hS X M'.obj M'.property A ⟶
            (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
                (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property).obj
              (chartSchemeEtaleModule B S hS X L'.obj L'.property A) =>
          (m.val.app (op V)).hom x)
        (chartSchemeModuleIsoRestrictModule_naturality B S hS X A u)).trans
      (DCAG.SheafOfModules.comp_val_app_hom_apply
        (chartSchemeModuleIsoRestrictModule B S hS X M'.obj M'.property A).hom
        ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
            (chartScheme A) (chartFppfObject B S hS X A).left.property).map
          ((chartSchemeEtaleModuleFunctor B S hS X A).map u))
        (op V) x))

/-- Naturality of `chartSchemeModuleIsoChartPush` after `chartPushEquiv`, on a section. -/
theorem chartPushEquiv_chartSchemeModuleIsoChartPush_naturality_apply (A : SmallEtale B S hS X.1)
    {M' L' : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (u : M' ⟶ L')
    (V : (chartScheme A).Opens)
    (x : (chartSchemeModule B S hS X M'.obj M'.property A).val.obj (op V)) :
    chartPushEquiv B S hS X L'.obj A V
        (((chartSchemeModuleIsoChartPush B S hS X L'.obj L'.property A).hom.val.app (op V)).hom
          ((((chartSchemeModuleFunctor B S hS X A).map u).val.app (op V)).hom x)) =
      (u.hom.val.app (op (openChartOfComparison B S hS X A V))).hom
        (chartPushEquiv B S hS X M'.obj A V
          (((chartSchemeModuleIsoChartPush B S hS X M'.obj M'.property A).hom.val.app
            (op V)).hom x)) :=
  (chartPushEquiv_chartSchemeModuleIsoChartPush_apply B S hS X L'.obj L'.property A V
        ((((chartSchemeModuleFunctor B S hS X A).map u).val.app (op V)).hom x)).trans
    ((congrArg
        (fun z : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
              (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X L'.obj L'.property A)).val.obj (op V) =>
          chartSectionsLinearEquiv B S hS X L'.obj L'.property A V z)
        (chartSchemeModuleIsoRestrictModule_naturality_val_app_apply B S hS X A u V x)).trans
      ((chartSectionsLinearEquiv_naturality_apply B S hS X A u V
            (((chartSchemeModuleIsoRestrictModule B S hS X M'.obj M'.property A).hom.val.app
              (op V)).hom x)).trans
        (congrArg
          (fun w : M'.obj.val.obj (op (openChartOfComparison B S hS X A V)) ↦
            (u.hom.val.app (op (openChartOfComparison B S hS X A V))).hom w)
          (chartPushEquiv_chartSchemeModuleIsoChartPush_apply B S hS X M'.obj M'.property A V
            x).symm)))

/-- Naturality of `chartSchemeModuleIsoChartPush` on a section. -/
theorem chartSchemeModuleIsoChartPush_naturality_val_app_apply (A : SmallEtale B S hS X.1)
    {M' L' : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (u : M' ⟶ L')
    (V : (chartScheme A).Opens)
    (x : (chartSchemeModule B S hS X M'.obj M'.property A).val.obj (op V)) :
    ((chartSchemeModuleIsoChartPush B S hS X L'.obj L'.property A).hom.val.app (op V)).hom
        ((((chartSchemeModuleFunctor B S hS X A).map u).val.app (op V)).hom x) =
      (((SheafOfModules.pushforward.{u}
            (chartComparisonRingMap B S hS X A)).map u.hom).val.app (op V)).hom
        (((chartSchemeModuleIsoChartPush B S hS X M'.obj M'.property A).hom.val.app
          (op V)).hom x) :=
  (chartPushEquiv B S hS X L'.obj A V).injective
    ((chartPushEquiv_chartSchemeModuleIsoChartPush_naturality_apply B S hS X A u V x).trans
      (chartPushEquiv_pushforward_map_apply B S hS X M'.obj L'.obj u.hom A V
        (((chartSchemeModuleIsoChartPush B S hS X M'.obj M'.property A).hom.val.app
          (op V)).hom x)).symm)

/-- The isomorphism `chartSchemeModuleIsoChartPush` is natural in the module. -/
theorem chartSchemeModuleIsoChartPush_naturality (A : SmallEtale B S hS X.1)
    {M' L' : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (u : M' ⟶ L') :
    (chartSchemeModuleFunctor B S hS X A).map u ≫
        (chartSchemeModuleIsoChartPush B S hS X L'.obj L'.property A).hom =
      (chartSchemeModuleIsoChartPush B S hS X M'.obj M'.property A).hom ≫
        (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map u.hom :=
  DCAG.SheafOfModules.comp_eq_of_forall_val_app_apply_unop
    ((chartSchemeModuleFunctor B S hS X A).map u)
    (chartSchemeModuleIsoChartPush B S hS X L'.obj L'.property A).hom
    (chartSchemeModuleIsoChartPush B S hS X M'.obj M'.property A).hom
    ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map u.hom)
    fun V x ↦ chartSchemeModuleIsoChartPush_naturality_val_app_apply B S hS X A u V x

section KIncrease

variable (I : IdealSheaves B S hS X.1 X.2)
    (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G F : Modules.{u, u} B S hS X.1 X.2)

/-- `chartPushFactor_comp_idealPowSmulMap` after `chartSchemeModuleIsoChartPush`. -/
theorem chartSchemeModuleIsoChartPush_hom_comp_chartPushFactor_comp_idealPowSmulMap
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n)
    (hqn : (idealPowModule I n G).IsQuasicoherentOnSite) :
    (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom ≫
        chartPushFactor B S hS X I hIc G hIq hGq A n ≫
          DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
            (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h =
      (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom ≫
        chartPushHomOfLE B S hS X I G A h ≫
          chartPushFactor B S hS X I hIc G hIq hGq A k :=
  whisker_eq _
    (chartPushFactor_comp_idealPowSmulMap B S hS X I hIc G hIq hGq A h)

/-- `chartSchemeModuleIsoChartPush_naturality` for `ℐⁿ𝒢 ⟶ ℐᵏ𝒢`, followed by `chartPushFactor`. -/
theorem chartSchemeModuleIsoChartPush_hom_comp_chartPushHomOfLE_comp_chartPushFactor
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n)
    (hqn : (idealPowModule I n G).IsQuasicoherentOnSite)
    (hqk : (idealPowModule I k G).IsQuasicoherentOnSite) :
    (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom ≫
        chartPushHomOfLE B S hS X I G A h ≫
          chartPushFactor B S hS X I hIc G hIq hGq A k =
      ((chartSchemeModuleFunctor B S hS X A).map
          (ObjectProperty.homMk
            (X := (⟨idealPowModule I n G, hqn⟩ :
              (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                (structureRingSheaf B S hS X)).FullSubcategory))
            (Y := (⟨idealPowModule I k G, hqk⟩ :
              (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                (structureRingSheaf B S hS X)).FullSubcategory))
            (idealPowModuleHomOfLE I G h)) ≫
        (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G) hqk A).hom) ≫
      chartPushFactor B S hS X I hIc G hIq hGq A k :=
  (Category.assoc (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom
      (chartPushHomOfLE B S hS X I G A h)
      (chartPushFactor B S hS X I hIc G hIq hGq A k)).symm.trans
    (CategoryTheory.eq_whisker
      (chartSchemeModuleIsoChartPush_naturality B S hS X A
        (ObjectProperty.homMk
          (X := (⟨idealPowModule I n G, hqn⟩ :
            (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
              (structureRingSheaf B S hS X)).FullSubcategory))
          (Y := (⟨idealPowModule I k G, hqk⟩ :
            (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
              (structureRingSheaf B S hS X)).FullSubcategory))
          (idealPowModuleHomOfLE I G h))).symm _)

/-- The isomorphism `chartSchemeModuleIsoChartPush` followed by `chartPushFactor` commutes with the
inclusions. -/
theorem chartSchemeModuleIsoChartPush_hom_comp_chartPushFactor_transition
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n)
    (hqn : (idealPowModule I n G).IsQuasicoherentOnSite)
    (hqk : (idealPowModule I k G).IsQuasicoherentOnSite) :
    (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom ≫
        chartPushFactor B S hS X I hIc G hIq hGq A n ≫
          DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
            (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h =
      (chartSchemeModuleFunctor B S hS X A).map
          (ObjectProperty.homMk
            (X := (⟨idealPowModule I n G, hqn⟩ :
              (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                (structureRingSheaf B S hS X)).FullSubcategory))
            (Y := (⟨idealPowModule I k G, hqk⟩ :
              (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                (structureRingSheaf B S hS X)).FullSubcategory))
            (idealPowModuleHomOfLE I G h)) ≫
        (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G) hqk A).hom ≫
          chartPushFactor B S hS X I hIc G hIq hGq A k :=
  (chartSchemeModuleIsoChartPush_hom_comp_chartPushFactor_comp_idealPowSmulMap
        B S hS X I hIc G hIq hGq A h hqn).trans
    ((chartSchemeModuleIsoChartPush_hom_comp_chartPushHomOfLE_comp_chartPushFactor
        B S hS X I hIc G hIq hGq A h hqn hqk).trans
      (Category.assoc _ _ _))

/-- The transition intertwining, postcomposed with an arbitrary morphism. -/
theorem chartPushFactor_transition_comp_right (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n)
    (hqn : (idealPowModule I n G).IsQuasicoherentOnSite)
    (hqk : (idealPowModule I k G).IsQuasicoherentOnSite)
    (t : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartSchemeModule B S hS X F hFq A) :
    ((chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom ≫
          chartPushFactor B S hS X I hIc G hIq hGq A n ≫
            DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
              (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h) ≫ t =
      ((chartSchemeModuleFunctor B S hS X A).map
            (ObjectProperty.homMk
              (X := (⟨idealPowModule I n G, hqn⟩ :
                (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                  (structureRingSheaf B S hS X)).FullSubcategory))
              (Y := (⟨idealPowModule I k G, hqk⟩ :
                (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                  (structureRingSheaf B S hS X)).FullSubcategory))
              (idealPowModuleHomOfLE I G h)) ≫
          (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G) hqk A).hom ≫
            chartPushFactor B S hS X I hIc G hIq hGq A k) ≫ t :=
  CategoryTheory.eq_whisker
    (chartSchemeModuleIsoChartPush_hom_comp_chartPushFactor_transition
      B S hS X I hIc G hIq hGq A h hqn hqk) t

/-- The transition intertwining, reassociated so that both sides are the composites which
`chartAlpha` is built from. -/
theorem chartSchemeModuleIsoChartPush_hom_comp_chartPushFactor_transition_comp
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n)
    (hqn : (idealPowModule I n G).IsQuasicoherentOnSite)
    (hqk : (idealPowModule I k G).IsQuasicoherentOnSite)
    (t : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartSchemeModule B S hS X F hFq A) :
    (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hqn A).hom ≫
        chartPushFactor B S hS X I hIc G hIq hGq A n ≫
          DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
            (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h ≫ t =
      (chartSchemeModuleFunctor B S hS X A).map
          (ObjectProperty.homMk
            (X := (⟨idealPowModule I n G, hqn⟩ :
              (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                (structureRingSheaf B S hS X)).FullSubcategory))
            (Y := (⟨idealPowModule I k G, hqk⟩ :
              (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
                (structureRingSheaf B S hS X)).FullSubcategory))
            (idealPowModuleHomOfLE I G h)) ≫
        (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G) hqk A).hom ≫
          chartPushFactor B S hS X I hIc G hIq hGq A k ≫ t :=
  (DCAG.CategoryTheory.comp_assoc₃ _ _ _ t).trans
    ((chartPushFactor_transition_comp_right B S hS X I hIc G F hIq hGq hFq A h hqn hqk t).trans
      (DCAG.CategoryTheory.comp_assoc₃ _ _ _ t).symm)

/-- The Hom-set transport of `chartAlpha` is the composite it is built from.  `chartAlpha` is the
inverse Hom-set transport of that composite, so this is `CategoryTheory.Equiv.apply_symm_apply`. -/
theorem chartSchemeModuleHomEquiv_chartAlpha
    (hN : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    chartSchemeModuleHomEquiv B S hS X (idealPowModule I k G) F
        (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) hFq A
        (chartAlpha B S hS X I hIc G F hN hIq hFq hG A k φ) =
      (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G)
          (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) A).hom ≫
        chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k ≫ φ ≫
          (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv :=
  (chartSchemeModuleHomEquiv B S hS X (idealPowModule I k G) F
    (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) hFq A).apply_symm_apply _

/-- For `n ≥ k` the morphism `chartAlpha` of `Iⁿ · 𝒢|_A ⟶ Iᵏ · 𝒢|_A` followed by `φ` is the
restriction of `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` followed by `chartAlpha` of `φ`. -/
theorem chartAlpha_idealPowSmulMap_comp
    (hN : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    chartAlpha B S hS X I hIc G F hN hIq hFq hG A n
        (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
          (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h ≫ φ) =
      (SheafOfModules.overFunctor (structureRingSheaf B S hS X) A).map
          (idealPowModuleHomOfLE I G h) ≫
        chartAlpha B S hS X I hIc G F hN hIq hFq hG A k φ := by
  have hn := isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG n
  have hk := isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k
  have hq := hG.toIsQuasicoherentOnSite
  refine (chartSchemeModuleHomEquiv B S hS X (idealPowModule I n G) F hn hFq A).injective ?_
  refine (chartSchemeModuleHomEquiv_chartAlpha B S hS X I hIc G F hN hIq hFq hG A n
    (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
      (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h ≫ φ)).trans ?_
  refine (DCAG.CategoryTheory.comp_comp_congr
    (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I n G) hn A).hom
    (chartPushFactor B S hS X I hIc G hIq hq A n)
    (Category.assoc (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
        (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h)
      φ (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv)).trans ?_
  refine (chartSchemeModuleIsoChartPush_hom_comp_chartPushFactor_transition_comp B S hS X I hIc G F
    hIq hq hFq A h hn hk (φ ≫ (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv)).trans ?_
  refine (whisker_eq _ (chartSchemeModuleHomEquiv_chartAlpha
    B S hS X I hIc G F hN hIq hFq hG A k φ).symm).trans ?_
  exact (chartSchemeModuleHomEquiv_overFunctor_map_comp B S hS X F hFq A
    (ObjectProperty.homMk
      (X := (⟨idealPowModule I n G, hn⟩ :
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (structureRingSheaf B S hS X)).FullSubcategory))
      (Y := (⟨idealPowModule I k G, hk⟩ :
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (structureRingSheaf B S hS X)).FullSubcategory))
      (idealPowModuleHomOfLE I G h))
    (chartAlpha B S hS X I hIc G F hN hIq hFq hG A k φ)).symm

end KIncrease

end AlgebraicGeometry.Space

end
