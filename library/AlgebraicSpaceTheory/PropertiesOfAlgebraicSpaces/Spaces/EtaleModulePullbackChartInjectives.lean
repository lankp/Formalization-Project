/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackChartInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure

/-!
# Modules on the localization at an étale chart

## Main definitions

* `AlgebraicGeometry.Space.chartLocalizationModuleEquivalence`: the `𝒪_X`-modules on the
  localization at an étale chart `W` are the `𝒪_W`-modules on the small étale site of `W`.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isEquivalence_chartLocalizationInverse`: the functor from the
  localization at a chart to the étale site of the chart is an equivalence.
* `AlgebraicGeometry.Space.SmallEtale.isContinuous_chartLocalizationInverse`: the functor from the
  localization at a chart to the étale site of the chart is continuous.

## References

* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace SmallEtale

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (X : SmallEtale B S hS F)

/-- The functor from the localization at a chart to the étale site of the chart is continuous. -/
instance isContinuous_chartLocalizationInverse :
    (chartLocalizationInverse B S hS F X).IsContinuous
      ((topology B S hS F).over X)
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X))) := by
  have : (chartLocalizationInverse B S hS F X).IsRightAdjoint :=
    (chartLocalizationEquivalence B S hS F X).isRightAdjoint_inverse
  exact Functor.isContinuous_iff_coverPreserving.2
    (coverPreserving_chartLocalizationInverse B S hS F X)

end SmallEtale

variable (X : AlgebraicSpaces B S hS)

/-- The statement of `isContinuous_chartLocalizationInverse` for the algebraic space of a chart. -/
instance isContinuous_chartLocalizationInverse_chartSpace (W : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalizationInverse B S hS X.1 W).IsContinuous
      ((SmallEtale.topology B S hS X.1).over W)
      (SmallEtale.topology B S hS (chartSpace B S hS X W).1) :=
  SmallEtale.isContinuous_chartLocalizationInverse B S hS X.1 W

/-- The `𝒪_X`-modules on the localization at an étale chart `W` are the `𝒪_W`-modules on the small
étale site of `W`. -/
noncomputable def chartLocalizationModuleEquivalence
    (W : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    SheafOfModules.{u}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O)).over W) ≌
      Modules.{u, u} B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2 := by
  let E : SmallEtale B S hS (chartSpace B S hS X W).1 ≌ Over W :=
    SmallEtale.chartLocalizationEquivalence B S hS X.1 W
  have hc1 : E.functor.IsContinuous
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over W) :=
    isContinuous_chartLocalization_chartSpace B S hS X W
  have hc2 : E.inverse.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over W)
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J :=
    isContinuous_chartLocalizationInverse_chartSpace B S hS X W
  let RX := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
  let RW := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
    (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).O)
  let φ : RW ⟶ (E.functor.sheafPushforwardContinuous RingCat.{u}
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over W)).obj (RX.over W) := 𝟙 _
  let ψ : RX.over W ⟶ (E.inverse.sheafPushforwardContinuous RingCat.{u}
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over W)
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1
        (chartSpace B S hS X W).2).J).obj RW := 𝟙 _
  have H₁ : Functor.whiskerRight (NatTrans.op E.counit) (RX.over W).obj =
      ψ.hom ≫ E.inverse.op.whiskerLeft φ.hom := by
    ext : 2
    exact rfl
  have H₂ : φ.hom ≫ E.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op E.unit) RW.obj = 𝟙 RW.obj := by
    ext : 2
    exact rfl
  exact SheafOfModules.pushforwardPushforwardEquivalence.{u} E φ ψ H₁ H₂

end AlgebraicGeometry.Space

end
