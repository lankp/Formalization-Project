/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSurjectiveIndexChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence

/-!
# Affine surjective charts over a base change

## Main definitions

* `AlgebraicGeometry.Space.pullbackIndexChart`: the base change along `V ⟶ U` of a chart of `X` over
  `X ×_Y U`, as a chart of `X`.
* `AlgebraicGeometry.Space.pullbackIndexChartHom`: the projection of `pullbackIndexChart` to the
  given chart.
* `AlgebraicGeometry.Space.pullbackChartDiagram`: the diagram of charts of `pullbackIndexChart` and
  `V`.
* `AlgebraicGeometry.Space.pullbackIndex`: the base change along `V ⟶ U` of a chart over `X ×_Y U`,
  as a chart over `X ×_Y V`.

## Main results

* `AlgebraicGeometry.Space.exists_isAffine_isSurjective_index`: if `f` is quasi-compact and `V` is
  affine, then `X ×_Y V` has a surjective étale morphism from an affine chart of `X`.
* `AlgebraicGeometry.Space.isPullback_chartLift_of_isPullback`: a cartesian square of charts over a
  morphism `V ⟶ U` of charts of `Y` gives one over `X ×_Y V ⟶ X ×_Y U`.
* `AlgebraicGeometry.Space.isPullback_pullbackIndexChart`: the cartesian square of schemes of
  `pullbackIndexChart`.
* `AlgebraicGeometry.Space.etale_pullback_fst_chartBaseChangeMap`: the projection from the fibre
  product to the given chart of `X` is étale.
* `AlgebraicGeometry.Space.chartBaseChangeMap_pullbackIndex`: the morphism to `V` of the chart
  `pullbackIndex` is the second projection.
* `AlgebraicGeometry.Space.exists_isAffine_isSurjective_index_pullback`: the base change of an
  affine surjective chart over `X ×_Y U` along a morphism of affine charts `V ⟶ U` is affine and
  surjective over `X ×_Y V`.

## References

* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-! ### An affine surjective chart over an affine chart of the target -/

/-- If `f` is quasi-compact and `V` is affine, then `X ×_Y V` has a surjective étale morphism from
an affine chart of `X`. -/
theorem exists_isAffine_isSurjective_index (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (hf : IsQuasiCompact B S hS f.hom) :
    ∃ j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op,
      IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS X.1).obj j.right.unop))
        ∧ IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map j.hom.unop).hom := by
  obtain ⟨W, p, hWaff, hpsurj, hpEtale⟩ :=
    exists_affine_etale_surjective_chart_chartBaseChange B S hS f V hV hf
  have hbEtale : IsEtale B S hS (p ≫
      (((SpacesEtale.inclusion B S hS X).obj (chartBaseChange B S hS f V)).hom.hom)) :=
    isEtale_comp B S hS hpEtale (chartBaseChange B S hS f V).property
  have hsurj : IsSurjective B S hS p :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS
      ((SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V)).1
      ((SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V)).property W p).1 hpsurj
  refine ⟨StructuredArrow.mk
      (Y := op (⟨CostructuredArrow.mk (p ≫
          (((SpacesEtale.inclusion B S hS X).obj (chartBaseChange B S hS f V)).hom.hom)),
        presheaf_etale_of_isEtale B S hS hbEtale⟩ : SmallEtale B S hS X.1))
      (ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk p) rfl)).op, hWaff, ?_⟩
  exact hsurj

/-! ### Base change of an index object along a morphism of charts of the target -/

section Pullback

variable (f : X ⟶ Y) {U : SmallEtale B S hS Y.1}
  (j₀ : StructuredArrow (op (chartBaseChange B S hS f U)) (comparisonFunctor B S hS X).op)

/-- The projections of the base changes of a morphism of étale spaces over `Y` form a cartesian
square. -/
theorem isPullback_projection_map {W Z : SpacesEtale B S hS Y} (n : W ⟶ Z) :
    IsPullback ((spacesBaseChange B S hS f).projection.app W)
      ((SpacesEtale.toSpaces B S hS X).map ((spacesBaseChange B S hS f).functor.map n))
      ((SpacesEtale.toSpaces B S hS Y).map n)
      ((spacesBaseChange B S hS f).projection.app Z) := by
  have hX : (SpacesEtale.toSpaces B S hS X).map ((spacesBaseChange B S hS f).functor.map n) ≫
      ((spacesBaseChange B S hS f).functor.obj Z).1.hom =
      ((spacesBaseChange B S hS f).functor.obj W).1.hom := Over.w _
  have hY : (SpacesEtale.toSpaces B S hS Y).map n ≫ Z.1.hom = W.1.hom := Over.w _
  refine IsPullback.of_bot ?_ ((spacesBaseChange B S hS f).projection.naturality n).symm
    ((spacesBaseChange B S hS f).isPullback Z)
  rw [hX, hY]
  exact (spacesBaseChange B S hS f).isPullback W

/-- A cartesian square of charts over a morphism of charts of `Y` is one of étale spaces. -/
theorem isPullback_chartDiagramSpaceMap (d : ChartDiagram B S hS X.1 Y.1 f.hom) (m : d.V ⟶ U)
    (ρ : d.U ⟶ j₀.right.unop)
    (hpb : IsPullback (yoneda.map d.g)
      (yoneda.map ((SmallEtale.toOver B S hS X.1).map ρ))
      (yoneda.map ((SmallEtale.toOver B S hS Y.1).map m))
      (yoneda.map (chartBaseChangeMap B S hS f U j₀))) :
    IsPullback (chartDiagramSpaceMap B S hS f d)
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map ρ))
      ((SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map m))
      (chartDiagramSpaceMap B S hS f (chartDiagramOfIndex B S hS f U j₀)) := by
  refine IsPullback.of_map_of_faithful (ObjectProperty.ι _) ?_
  change IsPullback (yoneda.map d.g)
    ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map ρ)).hom
    ((SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map m)).hom
    (yoneda.map (chartBaseChangeMap B S hS f U j₀))
  simp only [toSpaces_comparisonFunctor_map_hom]
  exact hpb

/-- A cartesian square of charts over a morphism `V ⟶ U` of charts of `Y` gives one over `X ×_Y V ⟶
X ×_Y U`. -/
theorem isPullback_chartLift_of_isPullback (d : ChartDiagram B S hS X.1 Y.1 f.hom) (m : d.V ⟶ U)
    (ρ : d.U ⟶ j₀.right.unop)
    (hpb : IsPullback (yoneda.map d.g)
      (yoneda.map ((SmallEtale.toOver B S hS X.1).map ρ))
      (yoneda.map ((SmallEtale.toOver B S hS Y.1).map m))
      (yoneda.map (chartBaseChangeMap B S hS f U j₀))) :
    IsPullback
      ((SpacesEtale.toSpaces B S hS X).map (indexOfChartDiagram B S hS f d).hom.unop)
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map ρ))
      ((SpacesEtale.toSpaces B S hS X).map
        ((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map m)))
      ((SpacesEtale.toSpaces B S hS X).map j₀.hom.unop) := by
  have hsq := isPullback_chartDiagramSpaceMap B S hS f j₀ d m ρ hpb
  have hT : (SpacesEtale.toSpaces B S hS X).map (indexOfChartDiagram B S hS f d).hom.unop ≫
      (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj d.V) =
      chartDiagramSpaceMap B S hS f d := chartLift_projection B S hS f d
  have hG : (SpacesEtale.toSpaces B S hS X).map j₀.hom.unop ≫
      (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj U) =
      chartDiagramSpaceMap B S hS f (chartDiagramOfIndex B S hS f U j₀) :=
    ObjectProperty.hom_ext _ (yoneda_map_chartBaseChangeMap B S hS f U j₀).symm
  have hover : ∀ {W Z : SpacesEtale B S hS X} (k : W ⟶ Z),
      (SpacesEtale.toSpaces B S hS X).map k ≫ Z.1.hom = W.1.hom := fun k ↦ Over.w _
  refine IsPullback.of_right (by rwa [hT, hG]) ?_ (isPullback_projection_map B S hS f _)
  refine ((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj U)).hom_ext ?_ ?_
  · rw [Category.assoc, ← (isPullback_projection_map B S hS f _).w, ← Category.assoc, hT]
    refine hsq.w.trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hG)).symm
  · rw [Category.assoc, hover, hover]
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hover j₀.hom.unop))).trans
      (hover ((comparisonFunctor B S hS X).map ρ))).symm

variable {V : SmallEtale B S hS Y.1} (m : V ⟶ U)

/-- The cartesian square of schemes of `pullbackIndexChart`. -/
theorem isPullback_pullbackIndexChart :
    IsPullback
      ((BigFppfOver.toScheme B S hS).map
        (pullback.snd (chartBaseChangeMap B S hS f U j₀)
          ((SmallEtale.toOver B S hS Y.1).map m)))
      ((BigFppfOver.toScheme B S hS).map
        (pullback.fst (chartBaseChangeMap B S hS f U j₀)
          ((SmallEtale.toOver B S hS Y.1).map m)))
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map m))
      ((BigFppfOver.toScheme B S hS).map (chartBaseChangeMap B S hS f U j₀)) := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  exact ((IsPullback.of_hasPullback (chartBaseChangeMap B S hS f U j₀)
    ((SmallEtale.toOver B S hS Y.1).map m)).map (BigFppfOver.toScheme B S hS)).flip

/-- The projection from the fibre product to the given chart of `X` is étale. -/
theorem etale_pullback_fst_chartBaseChangeMap :
    Etale ((BigFppfOver.toScheme B S hS).map
      (pullback.fst (chartBaseChangeMap B S hS f U j₀)
        ((SmallEtale.toOver B S hS Y.1).map m))) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_pullbackIndexChart B S hS f j₀ m)
    (etale_toScheme_toOver_map B S hS Y.1 m)

/-- The base change along `V ⟶ U` of a chart of `X` over `X ×_Y U`, as a chart of `X`. -/
noncomputable def pullbackIndexChart : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk (yoneda.map (pullback.fst (chartBaseChangeMap B S hS f U j₀)
      ((SmallEtale.toOver B S hS Y.1).map m)) ≫ j₀.right.unop.1.hom),
    etale_comp_of_scheme B S hS _ _
      (etale_pullback_fst_chartBaseChangeMap B S hS f j₀ m) j₀.right.unop.property⟩

/-- The projection of `pullbackIndexChart` to the given chart. -/
noncomputable def pullbackIndexChartHom :
    pullbackIndexChart B S hS f j₀ m ⟶ j₀.right.unop :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (pullback.fst (chartBaseChangeMap B S hS f U j₀)
      ((SmallEtale.toOver B S hS Y.1).map m)) rfl)

/-- The diagram of charts of `pullbackIndexChart` and `V`. -/
noncomputable def pullbackChartDiagram : ChartDiagram B S hS X.1 Y.1 f.hom where
  U := pullbackIndexChart B S hS f j₀ m
  V := V
  g := pullback.snd (chartBaseChangeMap B S hS f U j₀)
    ((SmallEtale.toOver B S hS Y.1).map m)
  comm := by
    have hd₀ : j₀.right.unop.1.hom ≫ f.hom =
        yoneda.map (chartBaseChangeMap B S hS f U j₀) ≫ U.1.hom :=
      (chartDiagramOfIndex B S hS f U j₀).comm
    have hmw : yoneda.map ((SmallEtale.toOver B S hS Y.1).map m) ≫ U.1.hom = V.1.hom :=
      CostructuredArrow.w m.hom
    change (yoneda.map (pullback.fst (chartBaseChangeMap B S hS f U j₀)
          ((SmallEtale.toOver B S hS Y.1).map m)) ≫ j₀.right.unop.1.hom) ≫ f.hom =
      yoneda.map (pullback.snd (chartBaseChangeMap B S hS f U j₀)
        ((SmallEtale.toOver B S hS Y.1).map m)) ≫ V.1.hom
    rw [Category.assoc, hd₀, ← hmw, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
      ← Functor.map_comp, pullback.condition]

/-- The base change along `V ⟶ U` of a chart over `X ×_Y U`, as a chart over `X ×_Y V`. -/
noncomputable def pullbackIndex :
    StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op :=
  indexOfChartDiagram B S hS f (pullbackChartDiagram B S hS f j₀ m)

/-- The morphism to `V` of the chart `pullbackIndex` is the second projection. -/
theorem chartBaseChangeMap_pullbackIndex :
    chartBaseChangeMap B S hS f V (pullbackIndex B S hS f j₀ m) =
      pullback.snd (chartBaseChangeMap B S hS f U j₀)
        ((SmallEtale.toOver B S hS Y.1).map m) :=
  chartBaseChangeMap_indexOfChartDiagram B S hS f (pullbackChartDiagram B S hS f j₀ m)

end Pullback

/-- The base change of an affine surjective chart over `X ×_Y U` along a morphism of affine charts
`V ⟶ U` is affine and surjective over `X ×_Y V`. -/
theorem exists_isAffine_isSurjective_index_pullback (f : X ⟶ Y) {U V : SmallEtale B S hS Y.1}
    (m : V ⟶ U)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj U)))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (j₀ : StructuredArrow (op (chartBaseChange B S hS f U)) (comparisonFunctor B S hS X).op)
    (hj₀aff : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj j₀.right.unop)))
    (hj₀ : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map j₀.hom.unop).hom) :
    ∃ (j₁ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
      (r : (SmallEtale.toOver B S hS X.1).obj j₁.right.unop ⟶
            (SmallEtale.toOver B S hS X.1).obj j₀.right.unop),
      IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS X.1).obj j₁.right.unop))
        ∧ IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map j₁.hom.unop).hom
        ∧ IsPullback
            ((BigFppfOver.toScheme B S hS).map (chartBaseChangeMap B S hS f V j₁))
            ((BigFppfOver.toScheme B S hS).map r)
            ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map m))
            ((BigFppfOver.toScheme B S hS).map (chartBaseChangeMap B S hS f U j₀)) := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS Y.1).obj U)) := hU
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS Y.1).obj V)) := hV
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS X.1).obj j₀.right.unop)) := hj₀aff
  refine ⟨pullbackIndex B S hS f j₀ m,
    pullback.fst (chartBaseChangeMap B S hS f U j₀) ((SmallEtale.toOver B S hS Y.1).map m),
    IsAffine.of_isPullback (isPullback_pullbackIndexChart B S hS f j₀ m), ?_, ?_⟩
  · have hsq := isPullback_chartLift_of_isPullback B S hS f j₀
      (pullbackChartDiagram B S hS f j₀ m) m (pullbackIndexChartHom B S hS f j₀ m)
      (((IsPullback.of_hasPullback (chartBaseChangeMap B S hS f U j₀)
        ((SmallEtale.toOver B S hS Y.1).map m)).map yoneda).flip)
    exact isSurjective_of_isPullback B S hS hsq.flip hj₀
  · rw [chartBaseChangeMap_pullbackIndex B S hS f j₀ m]
    exact isPullback_pullbackIndexChart B S hS f j₀ m

end AlgebraicGeometry.Space

end
