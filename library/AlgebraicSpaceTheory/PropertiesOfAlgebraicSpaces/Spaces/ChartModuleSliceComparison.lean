/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleSliceComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleGlueing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Restriction of modules to the charts is restriction to the slices

Let `X` be an algebraic space and let `U` be an étale chart of `X`. The small étale site of `U` is
equivalent to the slice `X_étale/U`
(`AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence`). Restriction of `𝒪_X`-modules to
`U` is restriction to the slice, read through this equivalence, and sheaves of modules on the two
sites are equivalent.

## Main definitions

* `AlgebraicGeometry.Space.chartModuleSliceReindex`: modules on the slice at a chart, as modules on
  the small étale site of the chart.
* `AlgebraicGeometry.Space.chartModuleRestrictionSliceIso`: restriction to a chart is restriction to
  the slice.
* `AlgebraicGeometry.Space.chartModuleSliceEquiv`: the equivalence of categories of modules.

## References

* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- A module on the slice of the small étale site of `X` at an étale chart `U`, as a module on the
small étale site of `U`, through the equivalence of this site with the slice. -/
noncomputable def chartModuleSliceReindex (U : SmallEtale B S hS X.1) :
    SheafOfModules.{u} ((structureRingSheaf B S hS X).over U) ⥤
      Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 :=
  @SheafOfModules.pushforward _ _ _ _
    (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
    ((SmallEtale.topology B S hS X.1).over U)
    (SmallEtale.chartLocalization B S hS X.1 U)
    (structureRingSheaf B S hS (chartSpace B S hS X U))
    ((structureRingSheaf B S hS X).over U)
    (isContinuous_chartLocalization_chartSpace B S hS X U)
    (𝟙 _)

/-- The functor from the small étale site of `U` to the slice `X_étale/U`, followed by the
projection of that slice, is continuous. -/
instance isContinuous_chartLocalization_comp_forget (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalization B S hS X.1 U ⋙ Over.forget U).IsContinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      (SmallEtale.topology B S hS X.1) :=
  smallEtalePostcomp_isContinuous B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)

/-- The map of structure sheaves over the functor from the small étale site of a chart to the slice.
It is the identity, since the two structure sheaves agree. -/
noncomputable abbrev chartSliceRingMap (U : SmallEtale B S hS X.1) :
    structureRingSheaf B S hS (chartSpace B S hS X U) ⟶
      ((SmallEtale.chartLocalization B S hS X.1 U).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
        ((SmallEtale.topology B S hS X.1).over U)).obj
          ((structureRingSheaf B S hS X).over U) :=
  𝟙 _

/-- The structure map of restriction to the slice at a chart. It is the identity, since the
structure sheaf of the slice is the restriction of `𝒪_X`. -/
noncomputable abbrev sliceRingMap (U : SmallEtale B S hS X.1) :
    (structureRingSheaf B S hS X).over U ⟶
      ((Over.forget U).sheafPushforwardContinuous RingCat.{u}
        ((SmallEtale.topology B S hS X.1).over U)
        (SmallEtale.topology B S hS X.1)).obj (structureRingSheaf B S hS X) :=
  𝟙 _

/-- The composite of `chartSliceRingMap` and `sliceRingMap` is the identity. -/
theorem chartSliceRingMap_comp (U : SmallEtale B S hS X.1) :
    chartSliceRingMap B S hS X U ≫
        ((SmallEtale.chartLocalization B S hS X.1 U).sheafPushforwardContinuous RingCat.{u}
          (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
          ((SmallEtale.topology B S hS X.1).over U)).map (sliceRingMap B S hS X U) =
      𝟙 _ :=
  (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

/-- Restriction of an `𝒪_X`-module to an étale chart `U` is restriction to the slice `X_étale/U`,
read through the equivalence of this slice with the small étale site of `U`. -/
noncomputable def chartModuleRestrictionSliceIso (U : SmallEtale B S hS X.1) :
    chartModuleRestriction B S hS X U ≅
      SheafOfModules.overFunctor (structureRingSheaf B S hS X) U ⋙
        chartModuleSliceReindex B S hS X U :=
  modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U) ≪≫
    (@SheafOfModules.pushforwardComp
        (SmallEtale B S hS (chartSpace B S hS X U).1) _ (Over U) _
        (SmallEtale B S hS X.1) _
        (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
        ((SmallEtale.topology B S hS X.1).over U)
        (SmallEtale.chartLocalization B S hS X.1 U)
        (structureRingSheaf B S hS (chartSpace B S hS X U))
        ((structureRingSheaf B S hS X).over U)
        (isContinuous_chartLocalization_chartSpace B S hS X U)
        (chartSliceRingMap B S hS X U)
        (SmallEtale.topology B S hS X.1) (Over.forget U)
        (structureRingSheaf B S hS X) inferInstance (sliceRingMap B S hS X U) ≪≫
      @SheafOfModules.pushforwardCongr
        (SmallEtale B S hS (chartSpace B S hS X U).1) _ (SmallEtale B S hS X.1) _
        (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
        (SmallEtale.topology B S hS X.1)
        (SmallEtale.chartLocalization B S hS X.1 U ⋙ Over.forget U)
        (structureRingSheaf B S hS (chartSpace B S hS X U))
        (structureRingSheaf B S hS X)
        (isContinuous_chartLocalization_comp_forget B S hS X U) _ _
        (chartSliceRingMap_comp B S hS X U)).symm

/-! ### The chartwise pullback of modules is the slice pullback -/

/-- Composition with a morphism of charts, followed by the comparison functor at the larger chart,
is continuous. -/
instance isContinuous_smallEtalePostcomp_comp_chartLocalization
    {V U : SmallEtale B S hS X.1} {f : V ⟶ U} :
    (smallEtalePostcomp B S hS (chartMap B S hS X f) (isEtale_chartMap B S hS X f) ⋙
        SmallEtale.chartLocalization B S hS X.1 U).IsContinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X V).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  @Functor.isContinuous_comp _ _ _ _ _ _
    (smallEtalePostcomp B S hS (chartMap B S hS X f) (isEtale_chartMap B S hS X f))
    (SmallEtale.chartLocalization B S hS X.1 U)
    (SmallEtale.topology B S hS (chartSpace B S hS X V).1)
    (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
    ((SmallEtale.topology B S hS X.1).over U) inferInstance
    (isContinuous_chartLocalization_chartSpace B S hS X U)

/-- The comparison functor at the smaller chart, followed by the functor of slices of a morphism of
charts, is continuous. -/
instance isContinuous_chartLocalization_comp_overMap
    {V U : SmallEtale B S hS X.1} {f : V ⟶ U} :
    (SmallEtale.chartLocalization B S hS X.1 V ⋙ Over.map f).IsContinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X V).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  Functor.isContinuous_comp _ _ _ ((SmallEtale.topology B S hS X.1).over V) _

/-! ### The reindexing is an equivalence -/

/-- The inverse of the equivalence between the small étale site of a chart and the slice is
continuous. -/
instance isContinuous_chartLocalizationEquivalence_inverse_chartSpace (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).inverse.IsContinuous
      ((SmallEtale.topology B S hS X.1).over U)
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1) :=
  @Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
    (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U)

/-- The map of structure sheaves over the inverse of the equivalence between the small étale site of
a chart and the slice, given by the counit. -/
noncomputable def chartSliceRingMapInverse (U : SmallEtale B S hS X.1) :
    (structureRingSheaf B S hS X).over U ⟶
      ((SmallEtale.chartLocalizationEquivalence B S hS X.1 U).inverse.sheafPushforwardContinuous
        RingCat.{u} ((SmallEtale.topology B S hS X.1).over U)
        (SmallEtale.topology B S hS (chartSpace B S hS X U).1)).obj
          (structureRingSheaf B S hS (chartSpace B S hS X U)) :=
  ⟨Functor.whiskerRight
    (NatTrans.op (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).counit)
    ((structureRingSheaf B S hS X).over U).obj⟩

/-- Modules on the slice of the small étale site of `X` at an étale chart `U` are equivalent to
modules on the small étale site of `U`, by restriction along the functor from this site to the
slice. -/
noncomputable def chartModuleSliceEquiv (U : SmallEtale B S hS X.1) :
    SheafOfModules.{u} ((structureRingSheaf B S hS X).over U) ≌
      Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 :=
  haveI : (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).functor.IsContinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
    isContinuous_chartLocalization_chartSpace B S hS X U
  SheafOfModules.pushforwardPushforwardEquivalence
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U)
    (S := structureRingSheaf B S hS (chartSpace B S hS X U))
    (R := (structureRingSheaf B S hS X).over U)
    (chartSliceRingMap B S hS X U) (chartSliceRingMapInverse B S hS X U)
    (NatTrans.ext (funext fun _ ↦ (Category.comp_id _).symm))
    (by
      apply NatTrans.ext
      funext V
      change ((structureRingSheaf B S hS X).over U).obj.map
            ((SmallEtale.chartLocalizationEquivalence B S hS X.1 U).counit.app
              ((SmallEtale.chartLocalizationEquivalence B S hS X.1 U).functor.obj V.unop)).op ≫
          ((structureRingSheaf B S hS X).over U).obj.map
            ((SmallEtale.chartLocalizationEquivalence B S hS X.1 U).functor.map
              ((SmallEtale.chartLocalizationEquivalence B S hS X.1 U).unit.app V.unop)).op =
        𝟙 _
      rw [← ((structureRingSheaf B S hS X).over U).obj.map_comp, ← op_comp,
        Equivalence.counit_app_functor, ← Functor.map_comp,
        (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).unitIso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, op_id]
      exact ((structureRingSheaf B S hS X).over U).obj.map_id _)

/-- The functor of `chartModuleSliceEquiv` is `chartModuleSliceReindex`. -/
theorem chartModuleSliceEquiv_functor (U : SmallEtale B S hS X.1) :
    (chartModuleSliceEquiv B S hS X U).functor = chartModuleSliceReindex B S hS X U := rfl

/-- `chartModuleSliceReindex` is an equivalence. -/
instance isEquivalence_chartModuleSliceReindex (U : SmallEtale B S hS X.1) :
    (chartModuleSliceReindex B S hS X U).IsEquivalence :=
  (chartModuleSliceEquiv B S hS X U).isEquivalence_functor

end AlgebraicGeometry.Space
