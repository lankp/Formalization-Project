/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartSectionsColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The regular functions on the chart of a limit are the colimit of those on the stage charts

Let `X = lim Xᵢ` be the limit in a limit situation and `U₀ ⟶ X₀` a morphism from an affine scheme to
its chosen stage. The ring of functions of the chart `X ×_{X₀} U₀` is the colimit of those of the
charts `Xᵢ ×_{X₀} U₀`.

## Main results

* `AlgebraicGeometry.Space.LimitSituation.isStagesColimit_chartAppTop`: the ring of functions of the
  chart of the limit is the filtered colimit of the rings of functions of the charts of the stages.

## References

* [Stacks Project, Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0)
* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 084U](https://stacks.math.columbia.edu/tag/084U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (A : LimitSituation B S hS X) {U₀ : BigAffineFppf B S hS}
    {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
    (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)
    (L : AffineChartSystem.LimitBridge C)

/-- The ring of functions of the chart of the limit is the filtered colimit of the rings of
functions of the charts of the stages. -/
theorem isStagesColimit_chartAppTop :
    DCAG.IsStagesColimit
      (G := fun i : A.Stages ↦ (Γ((stagesSchemeDiagram A C).obj (op i), ⊤) : Type u))
      (T := (Γ((stagesSchemeCone A C L).pt, ⊤) : Type u))
      (fun (i j : A.Stages) (h : i ≤ j) x ↦
        ((stagesSchemeDiagram A C).map (homOfLE h).op).appTop.hom x)
      (fun (i : A.Stages) x ↦ ((stagesSchemeCone A C L).π.app (op i)).appTop.hom x) := by
  have : ∀ a : (A.Stages)ᵒᵖ, IsAffine ((stagesSchemeDiagram A C).obj a) :=
    fun a ↦ isAffine_stagesSchemeDiagram_obj A C a
  exact isStagesColimit_appTop_of_isAffine_of_isLimit_of_directed
    (stagesSchemeDiagram A C) (stagesSchemeCone A C L) (isLimitStagesSchemeCone A C L)

end AlgebraicGeometry.Space.LimitSituation

end
