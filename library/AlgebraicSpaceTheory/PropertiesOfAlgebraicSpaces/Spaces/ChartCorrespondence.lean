/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartCorrespondence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Maps of sheaves over a morphism and the direct image

## Main definitions

* `AlgebraicGeometry.Space.ranChartCone`: the cone of the restrictions of the sections over `W` of
  the right Kan extension of `F` to the charts over `W`.
* `AlgebraicGeometry.Space.ranChartIsLimit`: the sections over `W` of the right Kan extension of `F`
  are the limit of the sections of `F` over the charts over `W`.
* `AlgebraicGeometry.Space.chartDiagramOfIndex`: the diagram of charts of a chart of `X` over `X ×_Y
  V`.
* `AlgebraicGeometry.Space.chartDiagramSpaceMap`: the morphism of a diagram of charts, as a morphism
  of algebraic spaces.
* `AlgebraicGeometry.Space.chartLift`: the morphism `U ⟶ X ×_Y V` of a diagram of charts.
* `AlgebraicGeometry.Space.indexOfChartDiagram`: the chart of `X` over `X ×_Y V` of a diagram of
  charts.
* `AlgebraicGeometry.Space.fmapChartCone`: the cone of the values of an `f`-map on the charts over
  `X ×_Y V`.
* `AlgebraicGeometry.Space.fmapRanApp`: the section over `X ×_Y V` that an `f`-map assigns to a
  section over the chart `V`.
* `AlgebraicGeometry.Space.fmapRan`: the homomorphism from `Q` to the direct image of `P` that an
  `f`-map defines.
* `AlgebraicGeometry.Space.ranFmap`: the `f`-map of a homomorphism from `Q` to the direct image of
  `P`.
* `AlgebraicGeometry.Space.fmapRanEquiv`: the `f`-maps from `Q` to `P` are the homomorphisms from
  `Q` to the direct image of `P`, in its form as a Kan extension.
* `AlgebraicGeometry.Space.fmapDirectImageEquiv`: the `f`-maps from `Q` to `P` are the homomorphisms
  from `Q` to the direct image of `P`.

## Main results

* `AlgebraicGeometry.Space.ranChartCone_π_map`: the restriction to a chart is compatible with a
  morphism of étale spaces over `X`.
* `AlgebraicGeometry.Space.ranChartCone_π_ext`: two sections of the right Kan extension are equal if
  their restrictions to all charts are.
* `AlgebraicGeometry.Space.ChartDiagram.ext`: two diagrams of charts are equal if their charts and
  their morphisms are.
* `AlgebraicGeometry.Space.chartDiagramSpaceMap_w`: a diagram of charts commutes in the category of
  algebraic spaces.
* `AlgebraicGeometry.Space.chartLift_projection`: the morphism `chartLift` followed by the
  projection is the morphism `U ⟶ V` of the diagram.
* `AlgebraicGeometry.Space.chartLift_unique`: the morphism `chartLift` is the only one over `X`
  whose composition with the projection is the morphism `U ⟶ V` of the diagram.
* `AlgebraicGeometry.Space.chartDiagramOfIndex_indexOfChartDiagram`: the diagram of the chart
  `indexOfChartDiagram f d` is `d`.
* `AlgebraicGeometry.Space.indexOfChartDiagram_chartDiagramOfIndex`: the chart over `X ×_Y V` of the
  diagram `chartDiagramOfIndex f V j` is `j`.
* `AlgebraicGeometry.Space.chartLift_naturality`: the morphism `chartLift` is compatible with
  restriction of the two charts.
* `AlgebraicGeometry.Space.FMap.ext`: two diagrams of charts are equal if their charts and their
  morphisms are.
* `AlgebraicGeometry.Space.fmapRanApp_π`: the restriction of `fmapRanApp` to a chart is the value of
  the `f`-map.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The pointwise limit of chart sections, for an arbitrary sheaf -/

/-- The cone of the restrictions of the sections over `W` of the right Kan extension of `F` to the
charts over `W`. -/
noncomputable abbrev ranChartCone (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (W : SpacesEtale B S hS X) :
    Cone (StructuredArrow.proj (op W) (comparisonFunctor B S hS X).op ⋙ F) :=
  (Functor.RightExtension.mk _
    ((comparisonFunctor B S hS X).op.ranCounit.app F)).coneAt (op W)

/-- The sections over `W` of the right Kan extension of `F` are the limit of the sections of `F`
over the charts over `W`. -/
noncomputable def ranChartIsLimit (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (W : SpacesEtale B S hS X) :
    IsLimit (ranChartCone B S hS X F W) :=
  (comparisonFunctor B S hS X).op.isPointwiseRightKanExtensionRanCounit F (op W)

/-- The restriction to a chart is compatible with a morphism of étale spaces over `X`. -/
theorem ranChartCone_π_map (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) {W W' : SpacesEtale B S hS X} (k : W' ⟶ W)
    (j : StructuredArrow (op W') (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj F).obj (op W)) :
    (ranChartCone B S hS X F W').π.app j
        (((comparisonFunctor B S hS X).op.ran.obj F).map k.op a) =
      (ranChartCone B S hS X F W).π.app (StructuredArrow.mk (k.op ≫ j.hom)) a := by
  simp only [Functor.RightExtension.coneAt_π_app, types_comp_apply,
    Functor.RightExtension.mk_left, Functor.RightExtension.mk_hom, StructuredArrow.mk_right,
    StructuredArrow.mk_hom_eq_self, ← Functor.map_comp_apply]

/-- Two sections of the right Kan extension are equal if their restrictions to all charts are. -/
theorem ranChartCone_π_ext (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (W : SpacesEtale B S hS X)
    {a b : ((comparisonFunctor B S hS X).op.ran.obj F).obj (op W)}
    (h : ∀ j, (ranChartCone B S hS X F W).π.app j a =
      (ranChartCone B S hS X F W).π.app j b) :
    a = b :=
  (Types.isLimitEquivSections (ranChartIsLimit B S hS X F W)).injective
    (Subtype.ext (funext h))

/-- Equal charts over `W` have the same restriction. -/
theorem ranChartCone_π_congr (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (W : SpacesEtale B S hS X)
    {j j' : StructuredArrow (op W) (comparisonFunctor B S hS X).op} (h : j = j')
    (a : ((comparisonFunctor B S hS X).op.ran.obj F).obj (op W)) :
    HEq ((ranChartCone B S hS X F W).π.app j a)
      ((ranChartCone B S hS X F W).π.app j' a) := by
  subst h
  rfl

/-! ### Chart diagrams and the cartesian index category -/

/-- Two diagrams of charts are equal if their charts and their morphisms are. -/
theorem ChartDiagram.ext {f : X ⟶ Y} (d d' : ChartDiagram B S hS X.1 Y.1 f.hom)
    (hU : d.U = d'.U) (hV : d.V = d'.V) (hg : HEq d.g d'.g) : d = d' := by
  obtain ⟨U, V, g, c⟩ := d
  obtain ⟨U', V', g', c'⟩ := d'
  subst hU hV
  obtain rfl := eq_of_heq hg
  rfl

/-- The diagram of charts of a chart of `X` over `X ×_Y V`. -/
noncomputable def chartDiagramOfIndex (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V))
      (comparisonFunctor B S hS X).op) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := j.right.unop
  V := V
  g := chartBaseChangeMap B S hS f V j
  comm := by
    have hw := ((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj V)).w
    have hover : (SpacesEtale.toSpaces B S hS X).map j.hom.unop ≫
        ((spacesBaseChange B S hS f).functor.obj
          ((comparisonFunctor B S hS Y).obj V)).1.hom =
        ((comparisonFunctor B S hS X).obj j.right.unop).1.hom := Over.w _
    have key : ((SpacesEtale.toSpaces B S hS X).map j.hom.unop ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj V)) ≫
          ((comparisonFunctor B S hS Y).obj V).1.hom =
        ((comparisonFunctor B S hS X).obj j.right.unop).1.hom ≫ f := by
      rw [Category.assoc, hw, ← Category.assoc, hover]
    rw [yoneda_map_chartBaseChangeMap]
    exact (congrArg (fun q ↦ q.hom) key).symm

/-- The morphism of a diagram of charts, as a morphism of algebraic spaces. -/
def chartDiagramSpaceMap (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (SpacesEtale.toSpaces B S hS X).obj ((comparisonFunctor B S hS X).obj d.U) ⟶
      (SpacesEtale.toSpaces B S hS Y).obj ((comparisonFunctor B S hS Y).obj d.V) :=
  ObjectProperty.homMk (yoneda.map d.g)

/-- A diagram of charts commutes in the category of algebraic spaces. -/
theorem chartDiagramSpaceMap_w (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    chartDiagramSpaceMap B S hS f d ≫ ((comparisonFunctor B S hS Y).obj d.V).1.hom =
      ((comparisonFunctor B S hS X).obj d.U).1.hom ≫ f :=
  ObjectProperty.hom_ext _ d.comm.symm

/-- The morphism `U ⟶ X ×_Y V` of a diagram of charts. -/
noncomputable def chartLift (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (comparisonFunctor B S hS X).obj d.U ⟶
      (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj d.V) :=
  ObjectProperty.homMk (Over.homMk
    (((spacesBaseChange B S hS f).isPullback
        ((comparisonFunctor B S hS Y).obj d.V)).lift
      (chartDiagramSpaceMap B S hS f d)
      ((comparisonFunctor B S hS X).obj d.U).1.hom
      (chartDiagramSpaceMap_w B S hS f d))
    (((spacesBaseChange B S hS f).isPullback
      ((comparisonFunctor B S hS Y).obj d.V)).lift_snd _ _ _))

/-- The morphism `chartLift` followed by the projection is the morphism `U ⟶ V` of the diagram. -/
theorem chartLift_projection (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (SpacesEtale.toSpaces B S hS X).map (chartLift B S hS f d) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V) =
      chartDiagramSpaceMap B S hS f d :=
  ((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj d.V)).lift_fst _ _ _

/-- The morphism `chartLift` is the only one over `X` whose composition with the projection is the
morphism `U ⟶ V` of the diagram. -/
theorem chartLift_unique (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶
      (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj d.V))
    (hh : ((SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom = yoneda.map d.g) :
    h = chartLift B S hS f d := by
  refine (SpacesEtale.toSpaces B S hS X).map_injective ?_
  refine ((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj d.V)).hom_ext ?_ ?_
  · rw [chartLift_projection]
    exact ObjectProperty.hom_ext _ hh
  · exact (Over.w _).trans (Over.w _).symm

/-- The chart of `X` over `X ×_Y V` of a diagram of charts. -/
noncomputable def indexOfChartDiagram (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    StructuredArrow (op (chartBaseChange B S hS f d.V))
      (comparisonFunctor B S hS X).op :=
  StructuredArrow.mk (Y := op d.U) (chartLift B S hS f d).op

/-- The diagram of the chart `indexOfChartDiagram f d` is `d`. -/
theorem chartDiagramOfIndex_indexOfChartDiagram (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    chartDiagramOfIndex B S hS f d.V (indexOfChartDiagram B S hS f d) = d := by
  refine ChartDiagram.ext B S hS _ _ rfl rfl (heq_of_eq (yoneda.map_injective ?_))
  exact (yoneda_map_chartBaseChangeMap B S hS f d.V (indexOfChartDiagram B S hS f d)).trans
    (congrArg (fun q ↦ q.hom) (chartLift_projection B S hS f d))

/-- The chart over `X ×_Y V` of the diagram `chartDiagramOfIndex f V j` is `j`. -/
theorem indexOfChartDiagram_chartDiagramOfIndex (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V))
      (comparisonFunctor B S hS X).op) :
    indexOfChartDiagram B S hS f (chartDiagramOfIndex B S hS f V j) = j := by
  have key : chartLift B S hS f (chartDiagramOfIndex B S hS f V j) = j.hom.unop :=
    (chartLift_unique B S hS f (chartDiagramOfIndex B S hS f V j) j.hom.unop
      (yoneda_map_chartBaseChangeMap B S hS f V j).symm).symm
  exact (congrArg StructuredArrow.mk (congrArg Quiver.Hom.op key)).trans
    (StructuredArrow.eq_mk j).symm

/-- The statement of `chartLift_unique` for presheaves. -/
theorem chartLift_eq (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶
      (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj d.V))
    (hh : (SpacesEtale.toSpaces B S hS X).map h ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V) =
      chartDiagramSpaceMap B S hS f d) :
    h = chartLift B S hS f d :=
  chartLift_unique B S hS f d h (congrArg (fun q ↦ q.hom) hh)

/-- The morphism `chartLift` is compatible with restriction of the two charts. -/
theorem chartLift_naturality (f : X ⟶ Y) (d d' : ChartDiagram B S hS X.1 Y.1 f.hom)
    (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V)
    (hcond : (SmallEtale.toOver B S hS X.1).map i ≫ d.g =
      d'.g ≫ (SmallEtale.toOver B S hS Y.1).map j) :
    chartLift B S hS f d' ≫ (spacesBaseChange B S hS f).functor.map
        ((comparisonFunctor B S hS Y).map j) =
      (comparisonFunctor B S hS X).map i ≫ chartLift B S hS f d := by
  have hi : yoneda.map ((SmallEtale.toOver B S hS X.1).map i) ≫ d.U.1.hom = d'.U.1.hom :=
    CostructuredArrow.w i.hom
  let d'' : ChartDiagram B S hS X.1 Y.1 f.hom :=
    { U := d'.U
      V := d.V
      g := (SmallEtale.toOver B S hS X.1).map i ≫ d.g
      comm := by
        rw [← hi, Category.assoc, d.comm, CategoryTheory.Functor.map_comp, Category.assoc] }
  have hnat : (SpacesEtale.toSpaces B S hS X).map ((spacesBaseChange B S hS f).functor.map
        ((comparisonFunctor B S hS Y).map j)) ≫
      (spacesBaseChange B S hS f).projection.app
        ((comparisonFunctor B S hS Y).obj d.V) =
      (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d'.V) ≫
        (SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map j) :=
    (spacesBaseChange B S hS f).projection.naturality ((comparisonFunctor B S hS Y).map j)
  refine (chartLift_eq B S hS f d'' _ ?_).trans (chartLift_eq B S hS f d'' _ ?_).symm
  · rw [CategoryTheory.Functor.map_comp, Category.assoc, hnat, ← Category.assoc,
      chartLift_projection]
    refine ObjectProperty.hom_ext _ ((congrArg (yoneda.map d'.g ≫ ·)
      (toSpaces_comparisonFunctor_map_hom B S hS Y j)).trans ?_)
    exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map hcond.symm)
  · rw [CategoryTheory.Functor.map_comp, Category.assoc, chartLift_projection]
    refine ObjectProperty.hom_ext _ ((congrArg (· ≫ yoneda.map d.g)
      (toSpaces_comparisonFunctor_map_hom B S hS X i)).trans ?_)
    exact (yoneda.map_comp _ _).symm

/-! ### The bijection in the Kan-extension picture -/

/-- Two `f`-maps with the same components are equal. -/
@[ext]
theorem FMap.ext {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : F ⟶ G}
    {P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type u} {Q : (SmallEtale B S hS G)ᵒᵖ ⥤ Type u}
    {ξ ξ' : FMap B S hS F G m P Q} (h : ξ.app = ξ'.app) : ξ = ξ' := by
  obtain ⟨a, ha⟩ := ξ
  obtain ⟨a', ha'⟩ := ξ'
  obtain rfl : a = a' := h
  rfl

/-- The values of an `f`-map on equal diagrams and equal sections are equal. -/
theorem FMap.app_heq {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : F ⟶ G}
    {P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type u} {Q : (SmallEtale B S hS G)ᵒᵖ ⥤ Type u}
    (ξ : FMap B S hS F G m P Q) {d d' : ChartDiagram B S hS F G m} (h : d = d')
    {s : Q.obj (op d.V)} {s' : Q.obj (op d'.V)} (hs : HEq s s') :
    HEq (ξ.app d s) (ξ.app d' s') := by
  subst h
  obtain rfl := eq_of_heq hs
  rfl

section FixedData

variable (f : X ⟶ Y) (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))

/-- The cone of the values of an `f`-map on the charts over `X ×_Y V`. -/
noncomputable def fmapChartCone (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj)
    (V : SmallEtale B S hS Y.1) :
    Cone (StructuredArrow.proj (op (chartBaseChange B S hS f V))
      (comparisonFunctor B S hS X).op ⋙ P.obj) where
  pt := Q.obj.obj (op V)
  π :=
    { app := fun j ↦ TypeCat.ofHom fun s ↦ ξ.app (chartDiagramOfIndex B S hS f V j) s
      naturality := fun j₁ j₂ φ ↦ by
        refine (Category.id_comp _).trans (ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
        have hnat := ξ.naturality (chartDiagramOfIndex B S hS f V j₁)
          (chartDiagramOfIndex B S hS f V j₂) φ.right.unop (𝟙 V)
          ((chartBaseChangeMap_comp B S hS f V φ).symm.trans
            ((Category.comp_id (chartBaseChangeMap B S hS f V j₂)).symm.trans
              (congrArg (fun q ↦ chartBaseChangeMap B S hS f V j₂ ≫ q)
                ((SmallEtale.toOver B S hS Y.1).map_id V).symm))) s
        have h1 : (ConcreteCategory.hom (Q.obj.map (𝟙 V).op)) s = s := by simp
        exact (congrArg (ξ.app (chartDiagramOfIndex B S hS f V j₂)) h1.symm).trans
          (hnat.trans (congrArg
            (fun m ↦ (ConcreteCategory.hom (P.obj.map m))
              (ξ.app (chartDiagramOfIndex B S hS f V j₁) s))
            (Quiver.Hom.op_unop φ.right))) }

/-- The section over `X ×_Y V` that an `f`-map assigns to a section over the chart `V`. -/
noncomputable def fmapRanApp (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj)
    (V : SmallEtale B S hS Y.1) (s : Q.obj.obj (op V)) :
    ((comparisonFunctor B S hS X).op.ran.obj P.obj).obj
      (op (chartBaseChange B S hS f V)) :=
  (ranChartIsLimit B S hS X P.obj (chartBaseChange B S hS f V)).lift
    (fmapChartCone B S hS f P Q ξ V) s

/-- The restriction of `fmapRanApp` to a chart is the value of the `f`-map. -/
theorem fmapRanApp_π (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V))
      (comparisonFunctor B S hS X).op) (s : Q.obj.obj (op V)) :
    (ranChartCone B S hS X P.obj (chartBaseChange B S hS f V)).π.app j
        (fmapRanApp B S hS f P Q ξ V s) =
      ξ.app (chartDiagramOfIndex B S hS f V j) s :=
  ConcreteCategory.congr_hom
    ((ranChartIsLimit B S hS X P.obj (chartBaseChange B S hS f V)).fac
      (fmapChartCone B S hS f P Q ξ V) j) s

/-- The map on sections that an `f`-map defines is compatible with restriction. -/
theorem fmapRanApp_map (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) {V V' : SmallEtale B S hS Y.1}
    (g : V' ⟶ V) (s : Q.obj.obj (op V)) :
    fmapRanApp B S hS f P Q ξ V' ((ConcreteCategory.hom (Q.obj.map g.op)) s) =
      (ConcreteCategory.hom (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
        ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map g)).op))
        (fmapRanApp B S hS f P Q ξ V s) := by
  refine ranChartCone_π_ext B S hS X P.obj (chartBaseChange B S hS f V') (fun j ↦ ?_)
  rw [fmapRanApp_π, ranChartCone_π_map B S hS X P.obj
    ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map g)) j, fmapRanApp_π]
  let j' := StructuredArrow.mk (((spacesBaseChange B S hS f).functor.map
    ((comparisonFunctor B S hS Y).map g)).op ≫ j.hom)
  have hcond : (SmallEtale.toOver B S hS X.1).map (𝟙 j.right.unop) ≫
      (chartDiagramOfIndex B S hS f V j').g =
      (chartDiagramOfIndex B S hS f V' j).g ≫ (SmallEtale.toOver B S hS Y.1).map g := by
    simp only [CategoryTheory.Functor.map_id]
    exact chartBaseChangeMap_map B S hS f g j
  exact (ξ.naturality (chartDiagramOfIndex B S hS f V j') (chartDiagramOfIndex B S hS f V' j)
    (𝟙 j.right.unop) g hcond s).trans
      (ConcreteCategory.congr_hom (P.obj.map_id (op j.right.unop)) _)

/-- The homomorphism from `Q` to the direct image of `P` that an `f`-map defines. -/
noncomputable def fmapRan (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    Q ⟶ (smallEtaleDirectImageRan B S hS f).obj P :=
  ObjectProperty.homMk
    { app := fun A ↦ TypeCat.ofHom (fmapRanApp B S hS f P Q ξ A.unop)
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _
        fun s ↦ fmapRanApp_map B S hS f P Q ξ g.unop s }

/-- The values of the right Kan extension of `P` at the charts of two chart diagrams are compatible
with restriction. -/
theorem ranChartCone_π_indexOfChartDiagram_map (d d' : ChartDiagram B S hS X.1 Y.1 f.hom)
    (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V)
    (hcond : (SmallEtale.toOver B S hS X.1).map i ≫ d.g =
      d'.g ≫ (SmallEtale.toOver B S hS Y.1).map j)
    (a : ((comparisonFunctor B S hS X).op.ran.obj P.obj).obj (op (chartBaseChange B S hS f d.V))) :
    (ranChartCone B S hS X P.obj (chartBaseChange B S hS f d'.V)).π.app
        (indexOfChartDiagram B S hS f d')
        ((ConcreteCategory.hom (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
          ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map j)).op)) a) =
      (ConcreteCategory.hom (P.obj.map i.op))
        ((ranChartCone B S hS X P.obj (chartBaseChange B S hS f d.V)).π.app
          (indexOfChartDiagram B S hS f d) a) := by
  have hlift : ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map j)).op ≫
      (indexOfChartDiagram B S hS f d').hom =
      (indexOfChartDiagram B S hS f d).hom ≫ (comparisonFunctor B S hS X).op.map i.op :=
    congrArg Quiver.Hom.op (chartLift_naturality B S hS f d d' i j hcond)
  rw [ranChartCone_π_map B S hS X P.obj (W := chartBaseChange B S hS f d.V)
    (W' := chartBaseChange B S hS f d'.V)
    ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map j))
    (indexOfChartDiagram B S hS f d'), hlift]
  exact (congrArg (fun φ ↦ (ConcreteCategory.hom φ) a)
    ((ranChartCone B S hS X P.obj (chartBaseChange B S hS f d.V)).w
      (StructuredArrow.homMk (f := indexOfChartDiagram B S hS f d)
        (f' := StructuredArrow.mk ((indexOfChartDiagram B S hS f d).hom ≫
          (comparisonFunctor B S hS X).op.map i.op)) i.op rfl))).symm

/-- The `f`-map of a homomorphism from `Q` to the direct image of `P`. -/
noncomputable def ranFmap (ψ : Q ⟶ (smallEtaleDirectImageRan B S hS f).obj P) :
    FMap B S hS X.1 Y.1 f.hom P.obj Q.obj where
  app := fun d s ↦ (ranChartCone B S hS X P.obj (chartBaseChange B S hS f d.V)).π.app
    (indexOfChartDiagram B S hS f d) (ψ.hom.app (op d.V) s)
  naturality := fun d d' i j hcond s ↦ by
    have hψ := congrArg (fun φ ↦ (ConcreteCategory.hom φ) s) (ψ.hom.naturality j.op)
    simp only [types_comp_apply] at hψ
    exact (congrArg ((ranChartCone B S hS X P.obj (chartBaseChange B S hS f d'.V)).π.app
      (indexOfChartDiagram B S hS f d')) hψ).trans
      (ranChartCone_π_indexOfChartDiagram_map B S hS f P d d' i j hcond (ψ.hom.app (op d.V) s))

/-- The `f`-maps from `Q` to `P` are the homomorphisms from `Q` to the direct image of `P`, in its
form as a Kan extension. -/
noncomputable def fmapRanEquiv :
    FMap B S hS X.1 Y.1 f.hom P.obj Q.obj ≃
      (Q ⟶ (smallEtaleDirectImageRan B S hS f).obj P) where
  toFun := fmapRan B S hS f P Q
  invFun := ranFmap B S hS f P Q
  left_inv ξ := by
    refine FMap.ext B S hS (funext fun d ↦ funext fun s ↦ ?_)
    refine (fmapRanApp_π B S hS f P Q ξ d.V (indexOfChartDiagram B S hS f d) s).trans ?_
    exact eq_of_heq (FMap.app_heq B S hS ξ
      (chartDiagramOfIndex_indexOfChartDiagram B S hS f d) HEq.rfl)
  right_inv ψ := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun A ↦
      ConcreteCategory.hom_ext _ _ fun s ↦ ?_))
    refine ranChartCone_π_ext B S hS X P.obj (chartBaseChange B S hS f A.unop) (fun j ↦ ?_)
    refine Eq.trans (fmapRanApp_π B S hS f P Q (ranFmap B S hS f P Q ψ) A.unop j s) ?_
    exact eq_of_heq (ranChartCone_π_congr B S hS X P.obj (chartBaseChange B S hS f A.unop)
      (indexOfChartDiagram_chartDiagramOfIndex B S hS f A.unop j) (ψ.hom.app A s))

end FixedData

/-! ### The chart correspondence -/

/-- The `f`-maps from `Q` to `P` are the homomorphisms from `Q` to the direct image of `P`. -/
@[stacks 03G4 "f-maps and maps to the direct image"]
noncomputable def fmapDirectImageEquiv (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) :
    FMap B S hS X.1 Y.1 f.hom P.obj Q.obj ≃
      (Q ⟶ (smallEtaleDirectImage B S hS f).obj P) :=
  (fmapRanEquiv B S hS f P Q).trans
    { toFun := fun ψ ↦ ψ ≫ (smallEtaleDirectImageRanIso B S hS f).inv.app P
      invFun := fun ψ ↦ ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P
      left_inv := fun ψ ↦ (Category.assoc _ _ _).trans
        ((congrArg (fun q ↦ ψ ≫ q)
          (Iso.inv_hom_id_app (smallEtaleDirectImageRanIso B S hS f) P)).trans
          (Category.comp_id ψ))
      right_inv := fun ψ ↦ (Category.assoc _ _ _).trans
        ((congrArg (fun q ↦ ψ ≫ q)
          (Iso.hom_inv_id_app (smallEtaleDirectImageRanIso B S hS f) P)).trans
          (Category.comp_id ψ)) }

end AlgebraicGeometry.Space

end
