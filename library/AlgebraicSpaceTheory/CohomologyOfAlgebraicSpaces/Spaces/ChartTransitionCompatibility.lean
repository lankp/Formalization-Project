/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartTransitionCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartHomEquivComponent
public import Preliminaries.Categories.EqToHomAbsorption

/-!
# The inclusions `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` at a chart

## Main definitions

* `chartPushHomOfLE`: the restriction of `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` to the scheme of a chart.

## Main results

* `CategoryTheory.over_ext`: equality of objects of a slice.
* `chartPushFactor_comp_idealPowSmulMap`: `chartPushFactor` commutes with the inclusions.
* `openChartOfComparisonOver_eq`: the object of the slice at an open of the chart's scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.CategoryTheory

universe v₁ u₁ v₂ u₂

/-- Two objects of a slice are equal if their sources are equal and their structure morphisms
correspond. -/
theorem over_ext {C : Type u₁} [Category.{v₁} C] {A : C}
    {U V : CategoryTheory.Over A} (h : U.left = V.left) (hw : U.hom = eqToHom h ≫ V.hom) :
    U = V := by
  have key : ∀ {P Q : C} (e : P = Q) (f : P ⟶ A) (g : Q ⟶ A), f = eqToHom e ≫ g →
      CategoryTheory.Over.mk f = CategoryTheory.Over.mk g := by
    intro P Q e f g hfg
    subst e
    rw [eqToHom_refl, Category.id_comp] at hfg
    rw [hfg]
  exact key h U.hom V.hom hw

/-- Two objects of a slice are equal if their sources are equal and their structure morphisms
correspond under a faithful functor. -/
theorem over_ext_of_faithful {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (Fu : C ⥤ D) [Fu.Faithful] {A : C} {U V : CategoryTheory.Over A}
    (h : U.left = V.left)
    (hw : Fu.map U.hom = eqToHom (congrArg Fu.obj h) ≫ Fu.map V.hom) : U = V := by
  refine over_ext h (Fu.map_injective ?_)
  rw [Fu.map_comp, eqToHom_map]
  exact hw

end DCAG.CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The inclusions `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` at a chart -/

/-- The restriction of the inclusion `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` to the scheme of a chart. -/
abbrev chartPushHomOfLE (I : IdealSheaves B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS X.1 X.2) (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n) :
    chartPush B S hS X (idealPowModule I n G) A ⟶
      chartPush B S hS X (idealPowModule I k G) A :=
  (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map
    (idealPowModuleHomOfLE I G h)

/-- The morphisms `chartPushFactor` commute with the inclusions `ℐⁿ𝒢 ⟶ ℐᵏ𝒢` and `Iⁿ · 𝒢|_A ⟶ Iᵏ ·
𝒢|_A`. -/
theorem chartPushFactor_comp_idealPowSmulMap (I : IdealSheaves B S hS X.1 X.2)
    (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G : Modules.{u, u} B S hS X.1 X.2)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) {k n : ℕ} (h : k ≤ n) :
    chartPushFactor B S hS X I hIc G hIq hGq A n ≫
        DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
          (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h =
      chartPushHomOfLE B S hS X I G A h ≫
        chartPushFactor B S hS X I hIc G hIq hGq A k := by
  have hι : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
        (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h ≫
      DCAG.AlgebraicGeometry.IdealPowerColimit.submoduleι
        (DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
          (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A)) =
      DCAG.AlgebraicGeometry.IdealPowerColimit.submoduleι
        (DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
          (idealSheafDataOfChart B S hS X I hIc A) n (chartPush B S hS X G A)) :=
    DCAG.AlgebraicGeometry.IdealPower.idealPowerMultipleMap_comp_ι _ _ h
  have hmap : chartPushHomOfLE B S hS X I G A h ≫ chartPushι B S hS X I G A k =
      chartPushι B S hS X I G A n :=
    ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map_comp
        (idealPowModuleHomOfLE I G h) (idealPowModuleι I k G)).symm.trans
      (congrArg ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map)
        (idealPowModuleHomOfLE_comp_ι I G h))
  refine (cancel_mono (DCAG.AlgebraicGeometry.IdealPowerColimit.submoduleι
    (DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
      (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A)))).mp ?_
  rw [Category.assoc, Category.assoc, hι, chartPushFactor_comp_ι, chartPushFactor_comp_ι, hmap]

/-! ### The object of the slice at an open of the chart's scheme -/

/-- The object of the slice at a chart that belongs to an open of the chart's scheme. -/
theorem openChartOfComparisonOver_eq (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens) :
    openChartOfComparisonOver B S hS X A V =
      Over.mk (openChartInclusion B S hS X.1 A V) := by
  refine DCAG.CategoryTheory.over_ext_of_faithful
    (SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS)
    (openChart_eq_chartLocalization_opensObj B S hS X A V) ?_
  refine Eq.trans ?_ (CategoryTheory.eqToHom_comp_of_refl _ _).symm
  refine Eq.trans ?_ (toScheme_map_toOver_map_openChartInclusion B S hS X.1 A V).symm
  exact congrArg (fun f ↦ (BigFppfOver.toScheme B S hS).map f) (yonedaEquiv_yoneda_map _)

end AlgebraicGeometry.Space

end
