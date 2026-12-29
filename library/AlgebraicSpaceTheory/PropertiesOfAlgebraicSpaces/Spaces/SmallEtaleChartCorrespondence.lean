/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartCorrespondence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Preliminaries.Tags.StacksAttribute

/-!
# Maps of sheaves along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, let `F` be a sheaf of sets on the small étale site of `X` and `G` one on the small
étale site of `Y`. Three sets are canonically in bijection: the maps `G ⟶ f_{small, *}F`, the
maps `f_{small}^{-1}G ⟶ F`, and the `f`-maps `G ⟶ F` — the families of maps of sections
`G(V) ⟶ F(U)` indexed by the commutative diagrams of étale scheme charts over `f`, compatible
with further étale restriction of both charts. This file constructs those bijections.

## Main definitions

* `AlgebraicGeometry.Space.chartDiagramOfBaseChangeArrow` and
  `AlgebraicGeometry.Space.baseChangeArrowOfChartDiagram` are the two directions of the
  identification of arrows into the cartesian base change `X ×_Y V` with commutative diagrams of
  étale scheme charts.
* `AlgebraicGeometry.Space.fMapDescendedSection` is the section of the direct image attached
  to an `f`-map, `AlgebraicGeometry.Space.descendedHomPresheaf` the resulting map of
  presheaves — the presheaf of sections on `Y` need not be a sheaf — and
  `AlgebraicGeometry.Space.descendedHom` the map of sheaves it is when that presheaf is one;
  `AlgebraicGeometry.Space.fMapOfPushforwardHom` is the inverse construction and
  `AlgebraicGeometry.Space.descendedHomEquiv` the bijection they make up, for a sheaf on the
  small étale site of `X` presented as the restriction of a spaces-étale sheaf.

## Implementation notes

The sheaves here are valued in `Type (u + 1)`, the universe of the objects of the two étale
sites. Consequently `AlgebraicGeometry.Space.comparisonRestriction` is a second instantiation of
`AlgebraicGeometry.Space.smallEtaleComparisonRestriction`, which is pinned to the universe
`Type u` of the structure rings, and `AlgebraicGeometry.Space.comparisonSectionsIso` is, for an
arbitrary sheaf, the pointwise-limit description of the sections of the direct image that
`AlgebraicGeometry.Space.chartIsLimit` gives for the structure sheaf.

`AlgebraicGeometry.Space.descendedHomEquiv` is stated relative to a presentation of the
source sheaf as the restriction of a spaces-étale sheaf;
`AlgebraicGeometry.Space.fMapEquivPushforwardHom` is obtained from it by taking the preimage of
the source sheaf under the comparison equivalence, and `AlgebraicGeometry.Space.descendedHom_map`
makes that independent of the chosen presentation.

## References

* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### Arrows into the cartesian base change and diagrams of charts -/

/-- An arrow from an étale scheme chart of `X` into the cartesian base change `X ×_Y V`
makes a commutative square with the structure morphisms of the two charts and `f`. -/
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

/-- The diagram of étale scheme charts over `f` attached to an arrow from a chart of the
source into the cartesian base change `X ×_Y V` of a chart `V` of the target: its vertical
morphism of schemes is `AlgebraicGeometry.Space.chartBaseChangeMap`, the Yoneda preimage of
the composite of the arrow with the cartesian projection. -/
noncomputable def chartDiagramOfBaseChangeArrow (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := U
  V := V
  g := chartBaseChangeMap B S hS f V (StructuredArrow.mk h.op)
  comm := chartBaseChangeMap_comm B S hS f U V h

/-- The vertical morphism of the diagram attached to an arrow into the cartesian base change
has, as its Yoneda morphism, the composite of the arrow with the cartesian projection. -/
theorem yoneda_map_chartDiagramOfBaseChangeArrow_g (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    yoneda.map (chartDiagramOfBaseChangeArrow B S hS f U V h).g =
      ((SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj V)).hom :=
  yoneda_map_chartBaseChangeMap B S hS f V (StructuredArrow.mk h.op)

/-- An arrow from a chart of the source into the cartesian base change `X ×_Y V` is
determined by the chartwise morphism it induces: it is a map into a fibre product whose two
projections are the Yoneda morphism of that chartwise morphism and the structure morphism of
the chart. -/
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

/-- The square expressing that the Yoneda morphism of the vertical morphism of a diagram of
charts and the structure morphism of its source chart agree over `Y`. -/
theorem baseChangeArrow_w (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (ObjectProperty.homMk (yoneda.map d.g) :
        (SpacesEtale.toSpaces B S hS X).obj ((comparisonFunctor B S hS X).obj d.U) ⟶
          (SpacesEtale.toSpaces B S hS Y).obj ((comparisonFunctor B S hS Y).obj d.V)) ≫
        ((comparisonFunctor B S hS Y).obj d.V).1.hom =
      ((comparisonFunctor B S hS X).obj d.U).1.hom ≫ f := by
  exact ObjectProperty.hom_ext _ d.comm.symm

/-- The arrow into the cartesian base change `X ×_Y V` attached to a commutative diagram of
étale scheme charts over `f`: the map into the fibre product given by the Yoneda morphism of
the vertical morphism of schemes and the structure morphism of the source chart. -/
noncomputable def baseChangeArrowOfChartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V :=
  ObjectProperty.homMk (Over.homMk
    (((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj d.V)).lift
        (ObjectProperty.homMk (yoneda.map d.g))
        ((comparisonFunctor B S hS X).obj d.U).1.hom (baseChangeArrow_w B S hS f d))
    (((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj d.V)).lift_snd _ _ (baseChangeArrow_w B S hS f d)))

/-- The arrow attached to a diagram of charts composed with the cartesian projection is the
Yoneda morphism of the vertical morphism of the diagram. -/
theorem yoneda_map_baseChangeArrowOfChartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    ((SpacesEtale.toSpaces B S hS X).map (baseChangeArrowOfChartDiagram B S hS f d) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom =
      yoneda.map d.g :=
  congrArg (fun k ↦ k.hom) (((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj d.V)).lift_fst
      (ObjectProperty.homMk (yoneda.map d.g))
      ((comparisonFunctor B S hS X).obj d.U).1.hom (baseChangeArrow_w B S hS f d))

/-- An arrow into the cartesian base change whose composite with the cartesian projection is
the Yoneda morphism of a given diagram of charts induces that diagram. -/
theorem chartDiagramOfBaseChangeArrow_g_eq (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : ((SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom = yoneda.map d.g) :
    (chartDiagramOfBaseChangeArrow B S hS f d.U d.V h).g = d.g :=
  yoneda.map_injective
    ((yoneda_map_chartDiagramOfBaseChangeArrow_g B S hS f d.U d.V h).trans hh)

/-- The diagram attached to the arrow of a diagram has the same vertical morphism. -/
theorem chartDiagramOfBaseChangeArrow_baseChangeArrow_g
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (chartDiagramOfBaseChangeArrow B S hS f d.U d.V
        (baseChangeArrowOfChartDiagram B S hS f d)).g = d.g :=
  chartDiagramOfBaseChangeArrow_g_eq B S hS f d _
    (yoneda_map_baseChangeArrowOfChartDiagram B S hS f d)

/-- The two constructions are mutually inverse: the arrow attached to the diagram of an arrow
is that arrow. -/
theorem baseChangeArrowOfChartDiagram_chartDiagram (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (h : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V) :
    baseChangeArrowOfChartDiagram B S hS f
        (chartDiagramOfBaseChangeArrow B S hS f U V h) = h :=
  chartBaseChangeMap_injective B S hS f
    (chartDiagramOfBaseChangeArrow_baseChangeArrow_g B S hS f
      (chartDiagramOfBaseChangeArrow B S hS f U V h))

/-- A square of arrows into cartesian base changes commutes exactly when the square of the
diagrams of charts they induce commutes. -/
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

/-- Right Kan extensions of presheaves of sets valued in `Type (u + 1)` exist along the
comparison functor of Stacks 03G1; instance search no longer finds the pointwise limits through
the `HasPointwiseRightKanExtension` abbreviation on its own. -/
instance hasPointwiseRightKanExtension_comparisonFunctor_succ (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type (u + 1)) :
    (comparisonFunctor B S hS X).op.HasPointwiseRightKanExtension F :=
  fun _ ↦ inferInstance

end AlgebraicGeometry.Space

end
