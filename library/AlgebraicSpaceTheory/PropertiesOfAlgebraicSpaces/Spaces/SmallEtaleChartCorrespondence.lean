/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartCorrespondence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Diagrams of charts and arrows into a base change

## Main definitions

* `AlgebraicGeometry.Space.chartDiagramOfBaseChangeArrow`: the diagram of charts over `f` of an
  arrow from a chart `U` of `X` to `X ×_Y V`.
* `AlgebraicGeometry.Space.baseChangeArrowOfChartDiagram`: the arrow `U ⟶ X ×_Y V` of a diagram of
  charts over `f`.

## Main results

* `AlgebraicGeometry.Space.chartBaseChangeMap_comm`: an arrow from a chart `U` of `X` to `X ×_Y V`
  gives a commutative square of the charts `U` and `V` over `f`.
* `AlgebraicGeometry.Space.yoneda_map_chartDiagramOfBaseChangeArrow_g`: the morphism `U ⟶ V` of the
  diagram of an arrow `U ⟶ X ×_Y V` is its composition with the projection.
* `AlgebraicGeometry.Space.chartBaseChangeMap_injective`: an arrow from a chart `U` of `X` to `X ×_Y
  V` is determined by the morphism `U ⟶ V`.
* `AlgebraicGeometry.Space.yoneda_map_baseChangeArrowOfChartDiagram`: the arrow of a diagram of
  charts, composed with the projection, is the morphism `U ⟶ V` of the diagram.
* `AlgebraicGeometry.Space.chartDiagramOfBaseChangeArrow_g_eq`: an arrow into `X ×_Y V` whose
  composition with the projection is the morphism of a diagram has this morphism in its diagram.
* `AlgebraicGeometry.Space.chartDiagramOfBaseChangeArrow_baseChangeArrow_g`: the diagram of the
  arrow of a diagram has the same morphism `U ⟶ V`.
* `AlgebraicGeometry.Space.baseChangeArrowOfChartDiagram_chartDiagram`: the arrow of the diagram of
  an arrow is that arrow.
* `AlgebraicGeometry.Space.chartDiagram_square_iff`: a square of arrows into base changes commutes
  if and only if the square of their diagrams of charts does.
* `AlgebraicGeometry.Space.hasPointwiseRightKanExtension_comparisonFunctor_succ`: Presheaves with
  values in `Type (u + 1)` have pointwise right Kan extensions along the functor from charts to
  étale spaces over `X`.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### Arrows into the cartesian base change and diagrams of charts -/

/-- An arrow from a chart `U` of `X` to `X ×_Y V` gives a commutative square of the charts `U` and
`V` over `f`. -/
theorem chartBaseChangeMap_comm (U : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    U.1.hom ≫ f.hom =
      yoneda.map (chartBaseChangeMap B S hS f V (StructuredArrow.mk h.op)) ≫ V.1.hom := by
  have hw : (SpacesEtale.toSpaces B S hS X).map h ≫ (chartBaseChange B S hS f V).1.hom =
      ((comparisonFunctor B S hS X).obj U).1.hom := Over.w h.hom
  have key : ((comparisonFunctor B S hS X).obj U).1.hom ≫ f =
      ((SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj V)) ≫
        ((comparisonFunctor B S hS Y).obj V).1.hom := by
    rw [Category.assoc, ((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj V)).w, ← hw, Category.assoc]
  rw [yoneda_map_chartBaseChangeMap]
  exact congrArg (fun k ↦ k.hom) key

/-- The diagram of charts over `f` of an arrow from a chart `U` of `X` to `X ×_Y V`. -/
noncomputable def chartDiagramOfBaseChangeArrow (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := U
  V := V
  g := chartBaseChangeMap B S hS f V (StructuredArrow.mk h.op)
  comm := chartBaseChangeMap_comm B S hS f U V h

/-- The morphism `U ⟶ V` of the diagram of an arrow `U ⟶ X ×_Y V` is its composition with the
projection. -/
theorem yoneda_map_chartDiagramOfBaseChangeArrow_g (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    yoneda.map (chartDiagramOfBaseChangeArrow B S hS f U V h).g =
      ((SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj V)).hom :=
  yoneda_map_chartBaseChangeMap B S hS f V (StructuredArrow.mk h.op)

/-- An arrow from a chart `U` of `X` to `X ×_Y V` is determined by the morphism `U ⟶ V`. -/
theorem chartBaseChangeMap_injective {U : SmallEtale B S hS X.1}
    {V : SmallEtale B S hS Y.1}
    {a b : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V}
    (hab : chartBaseChangeMap B S hS f V (StructuredArrow.mk a.op) =
      chartBaseChangeMap B S hS f V (StructuredArrow.mk b.op)) : a = b := by
  apply ObjectProperty.hom_ext
  apply (Over.forget X).map_injective
  refine ((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj V)).hom_ext ?_ ?_
  · exact ObjectProperty.hom_ext _
      ((yoneda_map_chartBaseChangeMap B S hS f V (StructuredArrow.mk a.op)).symm.trans
        ((congrArg yoneda.map hab).trans
          (yoneda_map_chartBaseChangeMap B S hS f V (StructuredArrow.mk b.op))))
  · exact (Over.w a.hom).trans (Over.w b.hom).symm

/-- The morphism `U ⟶ V` of a diagram of charts and the structure morphism of `U` agree over `Y`. -/
theorem baseChangeArrow_w (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (ObjectProperty.homMk (yoneda.map d.g) :
        (SpacesEtale.toSpaces B S hS X).obj ((comparisonFunctor B S hS X).obj d.U) ⟶
          (SpacesEtale.toSpaces B S hS Y).obj ((comparisonFunctor B S hS Y).obj d.V)) ≫
        ((comparisonFunctor B S hS Y).obj d.V).1.hom =
      ((comparisonFunctor B S hS X).obj d.U).1.hom ≫ f := by
  exact ObjectProperty.hom_ext _ d.comm.symm

/-- The arrow `U ⟶ X ×_Y V` of a diagram of charts over `f`. -/
noncomputable def baseChangeArrowOfChartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V :=
  ObjectProperty.homMk (Over.homMk
    (((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj d.V)).lift
        (ObjectProperty.homMk (yoneda.map d.g))
        ((comparisonFunctor B S hS X).obj d.U).1.hom (baseChangeArrow_w B S hS f d))
    (((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj d.V)).lift_snd _ _ (baseChangeArrow_w B S hS f d)))

/-- The arrow of a diagram of charts, composed with the projection, is the morphism `U ⟶ V` of the
diagram. -/
theorem yoneda_map_baseChangeArrowOfChartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    ((SpacesEtale.toSpaces B S hS X).map (baseChangeArrowOfChartDiagram B S hS f d) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom =
      yoneda.map d.g :=
  congrArg (fun k ↦ k.hom) (((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj d.V)).lift_fst
      (ObjectProperty.homMk (yoneda.map d.g))
      ((comparisonFunctor B S hS X).obj d.U).1.hom (baseChangeArrow_w B S hS f d))

/-- An arrow into `X ×_Y V` whose composition with the projection is the morphism of a diagram has
this morphism in its diagram. -/
theorem chartDiagramOfBaseChangeArrow_g_eq (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : ((SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom = yoneda.map d.g) :
    (chartDiagramOfBaseChangeArrow B S hS f d.U d.V h).g = d.g :=
  yoneda.map_injective
    ((yoneda_map_chartDiagramOfBaseChangeArrow_g B S hS f d.U d.V h).trans hh)

/-- The diagram of the arrow of a diagram has the same morphism `U ⟶ V`. -/
theorem chartDiagramOfBaseChangeArrow_baseChangeArrow_g
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (chartDiagramOfBaseChangeArrow B S hS f d.U d.V
        (baseChangeArrowOfChartDiagram B S hS f d)).g = d.g :=
  chartDiagramOfBaseChangeArrow_g_eq B S hS f d _
    (yoneda_map_baseChangeArrowOfChartDiagram B S hS f d)

/-- The arrow of the diagram of an arrow is that arrow. -/
theorem baseChangeArrowOfChartDiagram_chartDiagram (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    baseChangeArrowOfChartDiagram B S hS f
        (chartDiagramOfBaseChangeArrow B S hS f U V h) = h :=
  chartBaseChangeMap_injective B S hS f
    (chartDiagramOfBaseChangeArrow_baseChangeArrow_g B S hS f
      (chartDiagramOfBaseChangeArrow B S hS f U V h))

/-- A square of arrows into base changes commutes if and only if the square of their diagrams of
charts does. -/
theorem chartDiagram_square_iff {U U' : SmallEtale B S hS X.1}
    {V V' : SmallEtale B S hS Y.1}
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V)
    (h' : (comparisonFunctor B S hS X).obj U' ⟶ chartBaseChange B S hS f V')
    (i : U' ⟶ U) (j : V' ⟶ V) :
    (comparisonFunctor B S hS X).map i ≫ h =
        h' ≫ (spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map j) ↔
      (SmallEtale.toOver B S hS X.1).map i ≫
          (chartDiagramOfBaseChangeArrow B S hS f U V h).g =
        (chartDiagramOfBaseChangeArrow B S hS f U' V' h').g ≫
          (SmallEtale.toOver B S hS Y.1).map j := by
  have hi : chartBaseChangeMap B S hS f V
        (StructuredArrow.mk ((comparisonFunctor B S hS X).map i ≫ h).op) =
      (SmallEtale.toOver B S hS X.1).map i ≫
        chartBaseChangeMap B S hS f V (StructuredArrow.mk h.op) :=
    chartBaseChangeMap_comp B S hS f V (j₁ := StructuredArrow.mk h.op)
      (j₂ := StructuredArrow.mk ((comparisonFunctor B S hS X).map i ≫ h).op)
      (StructuredArrow.homMk i.op rfl)
  have hj : chartBaseChangeMap B S hS f V
        (StructuredArrow.mk (h' ≫ (spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map j)).op) =
      chartBaseChangeMap B S hS f V' (StructuredArrow.mk h'.op) ≫
        (SmallEtale.toOver B S hS Y.1).map j :=
    chartBaseChangeMap_map B S hS f j (StructuredArrow.mk h'.op)
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hi' := hi.symm
    rw [hc] at hi'
    exact hi'.trans hj
  · exact chartBaseChangeMap_injective B S hS f (hi.trans (hc.trans hj.symm))

/-! ### Sections of a spaces-étale sheaf as a limit over the scheme charts -/

/-- Presheaves with values in `Type (u + 1)` have pointwise right Kan extensions along the functor
from charts to étale spaces over `X`. -/
instance hasPointwiseRightKanExtension_comparisonFunctor_succ (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type (u + 1)) :
    (comparisonFunctor B S hS X).op.HasPointwiseRightKanExtension F :=
  fun _ ↦ inferInstance

end AlgebraicGeometry.Space

end
