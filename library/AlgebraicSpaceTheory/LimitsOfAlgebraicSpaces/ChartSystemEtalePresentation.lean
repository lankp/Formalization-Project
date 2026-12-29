/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartSystemEtalePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleGlobalSectionsFork
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# The chart system of a limit situation is a system of surjective étale charts

In the proof of Stacks 07SI one chooses an affine chart `U₀ ⟶ X₀` of the chosen stage of a limit
situation and uses the base changes `Uᵢ = Xᵢ ×_{X₀} U₀` as charts of the later stages.  Two
different constructions of those base changes are in the library and they had not been joined up:

* `AlgebraicGeometry.Space.LimitSituation.chartStagesDiagram` produces them as the diagram of
  *affine objects of the big fppf site* carried by an
  `AlgebraicGeometry.Space.AffineChartSystem`, which is what the consumer
  `isSectionsColimit_of_equalizerPresentation_of_relationChart` in the namespace
  `AlgebraicGeometry.Space.LimitSituation` takes its two systems of schemes to be; and
* `AlgebraicGeometry.Space.LimitSituation.stageSectionsEquivEqualizer`, the stagewise equalizer
  presentation of Stacks 07SG for the structure sheaf, wants its chart as an object of the *small
  étale site* `AlgebraicGeometry.Space.SmallEtale` of the stage, surjective on points, together
  with a relation chart in the `AlgebraicGeometry.Space.comparisonFunctor` form Stacks 03M8 asks
  for.

This file reads the first as the second, and the reading needs **no isomorphism of schemes**: a
chart system's value at a stage already *is* an object of the site with a morphism
`AlgebraicGeometry.Space.AffineChartSystem.stageMap` to that stage, so all that is missing is the
étale-chart property of that morphism, and that is a base change of the étale-chart property of
`U₀ ⟶ X₀` along the transition morphism.  The resulting object of the small étale site therefore
has the chart system's own object of the site underneath it, on the nose, and
`AlgebraicGeometry.Space.LimitSituation.toScheme_stagesEtaleChart` and
`.appTopHom_stagesSchemeHom` — the identification of the schemes and of the restriction maps — are
proved by `rfl`.

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.stagesEtaleChart`: the chart of a stage, as an object of
  the small étale site of that stage.

## Main results

* `AlgebraicGeometry.Space.exists_affine_isSurjective_etaleChart` and
  `AlgebraicGeometry.Space.LimitSituation.exists_affine_isSurjective_etaleChart_stage`:
  **Stacks 03H6 in the shape the chart system consumes** — a quasi-compact algebraic space, and
  so every stage of a limit situation, has an affine scheme-valued point which is an étale chart
  surjective on points.  This is what makes the hypotheses of the presentation below
  satisfiable, so that nothing here is vacuous.
* `AlgebraicGeometry.Space.AffineChartSystem.isEtaleChart_stageMap`: **Stacks 03G2, part (4), for
  the charts of a chart system** — the base change of an étale chart along a transition morphism
  is an étale chart.

## Implementation notes

*Why `AlgebraicGeometry.Space.smallBaseChange` is not used.*  That functor (Stacks 03G2, part (4))
base changes an étale chart along a *representable morphism of algebraic spaces* and builds its
value out of `CategoryTheory.Functor.relativelyRepresentable.fst`.  Its value at `U₀` is a
different object from the chart system's, so using it would owe an isomorphism of schemes between
the two and the compatibility of that isomorphism with the restriction maps
`AlgebraicGeometry.Space.LimitSituation.chartStagesRestriction`.  Proving the étale-chart property
directly from `AlgebraicGeometry.Space.AffineChartSystem.isPullback`, which is the same
base-change stability argument `smallBaseChange` itself uses, avoids both: the object is the chart
system's, so the two identifications are definitional.

*The relation square.*  The presheaf-level computation is three applications of the pasting
calculus for cartesian squares.  Writing `a`, `b` for the two projections of `Uⱼ = Xⱼ ×_{X₀} U₀`
and `a'`, `b'` for those of `Rⱼ = Xⱼ ×_{X₀} R₀`, cancelling `Uⱼ` out of `Rⱼ = Xⱼ ×_{X₀} R₀` gives
`Rⱼ = Uⱼ ×_{U₀} R₀`; pasting that with `R₀ = U₀ ×_{X₀} U₀` gives `Rⱼ = Uⱼ ×_{X₀} U₀`, the map
`Uⱼ ⟶ X₀` being `b ≫ f₀`; and cancelling `Uⱼ = Xⱼ ×_{X₀} U₀` out of *that* gives
`Rⱼ = Uⱼ ×_{Xⱼ} Uⱼ`, which is the square wanted.  It is carried into the spaces-étale site by
`CategoryTheory.IsPullback.of_map_of_faithful` along
`AlgebraicGeometry.Space.SpacesEtale.toSpaces` followed by the inclusion of algebraic spaces into
presheaves, exactly as in
`AlgebraicGeometry.Space.exists_etaleChart_isPullback_self`.

*No tag is attached to the base-change statements.*  Stacks 03G2, part (4) is carried by
`AlgebraicGeometry.Space.smallBaseChange` and Stacks 03MH by
`AlgebraicGeometry.Space.isSurjective_of_isPullback`; the two statements here are those results
read at a chart system, not second tag sites.

### Not proved here

**Stacks 07SI is not proved here and no `@[stacks]` attribute appears in this file.**  Of the four
hypotheses `e`, `eT`, `he`, `heT` left open by
`isSectionsColimit_of_equalizerPresentation_of_relationChart`, this file supplies exactly `e`, for
the structure sheaf; its own hypotheses on the chart of the chosen stage are satisfiable by
`AlgebraicGeometry.Space.LimitSituation.exists_affine_isSurjective_etaleChart_stage`, and those on
the relation by
`AlgebraicGeometry.Space.LimitSituation.exists_affine_relationChart_of_isAbsolutelySeparated` at a
separated stage.  What remains, relative to
`AlgebraicGeometry.Space.LimitSituation.isSectionsColimit_of_limitEqualizerPresentation_of_unit`:

* **`eT`, the presentation at the limit.**  Stacks 03M8 for the structure sheaf of the limit
  algebraic space, over the chart `U = lim Uᵢ` of
  `AlgebraicGeometry.Space.LimitSituation.chartStagesCone`.  Nothing *here* says that cone's
  vertex is an étale chart of the limit, nor that it is surjective on points, those being limit
  statements about the system of charts rather than stagewise ones.  Both are nevertheless
  proved, in `library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/ChartLimitEtaleChart.lean`, by
  exactly
  the base-change arguments of this file applied to the *limit projection* in place of a
  transition morphism: `AlgebraicGeometry.Space.LimitSituation.isPullback_limitChartToSpace`
  exhibits the vertex as `X ×_{X₀} U₀`, and
  `AlgebraicGeometry.Space.LimitSituation.isEtaleChart_limitChartToSpace` and
  `.isSurjective_limitChartToSpace` are the two stability statements at that square.
* **`he`, naturality in the stage.**  By
  `AlgebraicGeometry.Space.LimitSituation.stageSectionsEquivEqualizer_apply_val` the two sides are
  evaluation at the charts, so what is needed is the compatibility of the components of
  `AlgebraicGeometry.Space.LimitSituation.stageModuleUnitIso` with
  `AlgebraicGeometry.Space.modulePullbackCompIso`, the comparison through which
  `AlgebraicGeometry.Space.LimitSituation.stageTransition` is defined.  That compatibility is not
  established anywhere in the library.  It is not the components themselves that are
  missing: the component of the inverse image of the structure sheaf on the unit function is
  `AlgebraicGeometry.Space.modulePullbackUnitIso_inv_val_app_one`, corepresentability yielding
  that one value through the transpose computed in
  `PropertiesOfAlgebraicSpaces/Spaces/StructureSheafPullbackUnitSections.lean`.  What remains
  open is the compatibility with `AlgebraicGeometry.Space.modulePullbackCompIso` alone.
* **`heT`**, the same statement for the maps to the limit, and therefore dependent on `eT`.

Nothing here raises a compiler limit or disables a linter.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SG](https://stacks.math.columbia.edu/tag/07SG)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### An affine surjective étale chart of a quasi-compact algebraic space -/

section Existence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03H6, in the shape the chart system of Stacks 03WF consumes.**  A quasi-compact
algebraic space has an *affine* scheme-valued point which is an étale chart surjective on
points.

This is `AlgebraicGeometry.Space.isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`
with its affine object read as an object of the big *affine* fppf category, its étaleness read
as the étale-chart property (`AlgebraicGeometry.Space.presheaf_etale_of_isEtale`) and its
surjectivity read on points (Stacks 03H5,
`AlgebraicGeometry.Space.surjective_iff_surjective_pointsMap`).  It is what makes the
hypotheses of `AlgebraicGeometry.Space.LimitSituation.chartEqualizerPresentation`
satisfiable. -/
theorem exists_affine_isSurjective_etaleChart (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (hqc : IsQuasiCompactSpace B S hS F) :
    ∃ (U : BigAffineFppf B S hS)
      (f : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U) ⟶ F),
      IsEtaleChart B S hS F (CostructuredArrow.mk f) ∧ IsSurjective B S hS f := by
  obtain ⟨U, f, haff, hsurj, hetale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS F hF).1 hqc
  exact ⟨⟨U, haff⟩, f, presheaf_etale_of_isEtale B S hS hetale,
    (surjective_iff_surjective_pointsMap B S hS F hF U f).1 hsurj⟩

end Existence

/-! ### The charts of a chart system are surjective étale charts -/

section Chart

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Category.{u} I] {i₀ : I}
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}

namespace AffineChartSystem

variable (C : AffineChartSystem B S hS i₀ D U₀ f₀)

/-- **Stacks 03G2, part (4), for the charts of a chart system.**  If the scheme-valued point
`f₀ : yoneda U₀ ⟶ D i₀` a chart system is built from is an étale chart of the base stage, then
the projection of every chart `Uⱼ = Dⱼ ×_{D i₀} U₀` to its own stage is an étale chart of that
stage: the chart is the base change of `f₀` along the transition morphism
`AlgebraicGeometry.Space.AffineChartSystem.isPullback`, and the étale-chart property of a
morphism of presheaves is stable under base change.

The tag is carried by `AlgebraicGeometry.Space.smallBaseChange`; this is that stability read at
a chart system, and so is not a second tag site. -/
theorem isEtaleChart_stageMap
    (hf₀ : IsEtaleChart B S hS (D.obj i₀) (CostructuredArrow.mk f₀)) (j : Over i₀) :
    IsEtaleChart B S hS (D.obj j.left) (CostructuredArrow.mk (C.stageMap j)) :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback (C.isPullback j).flip hf₀

end AffineChartSystem

end Chart

/-! ### The chart of a stage of a limit situation, in its small étale site -/

namespace LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (A : LimitSituation B S hS hZ X) {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
  (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)
  (hf₀ : IsEtaleChart B S hS (A.system.obj (op A.base)) (CostructuredArrow.mk f₀))

/-- **The chart of a stage, as an object of the small étale site of that stage.**  The value of a
chart system at a stage is an affine object of the big fppf site of `S` with a projection to that
stage, and `AlgebraicGeometry.Space.AffineChartSystem.isEtaleChart_stageMap` makes that projection
an étale chart; so the pair is an object of the small étale site of the stage.

It is the *same* object of the site the chart system carries, so the underlying scheme is on the
nose the value of `AlgebraicGeometry.Space.LimitSituation.stagesSchemeDiagram`; see
`AlgebraicGeometry.Space.LimitSituation.toScheme_stagesEtaleChart`. -/
noncomputable def stagesEtaleChart (i : A.Stages) : SmallEtale B S hS (A.stage i.1).obj :=
  ⟨CostructuredArrow.mk (C.stageMap ((stagesOverEquivalence A).functor.obj (op i))),
    C.isEtaleChart_stageMap hf₀ _⟩

end LimitSituation

end AlgebraicGeometry.Space

end
