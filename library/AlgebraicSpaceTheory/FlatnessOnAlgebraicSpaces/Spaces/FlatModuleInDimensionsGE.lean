/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleInDimensionsGE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.InverseImageDeltaDimension
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FlatModuleLocusOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Flatness over the target in dimensions at least `n` for a module on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site which is
locally of finite type, let `F` be a quasi-coherent `𝒪_X`-module of finite type and let `n` be a
natural number.  Stacks 0CWS says that the following are equivalent:

1. for some commuting square of étale scheme charts `U ⟶ V` of `f` with both charts surjective,
   the restriction of `F` to `U` is flat over `V` in dimensions `≥ n` (Stacks 0CWG);
2. the same for every commuting square of étale scheme charts, surjective or not;
3. at every point of `|X|` at which `F` is not flat over `Y`, the transcendence degree of the
   point over its image is `< n` (Stacks 04NM).

Condition (3) mentions no chart, which is what makes (1) and (2) agree.

## Main definitions

* `AlgebraicGeometry.Space.HasSmallTrdegAtNonflatPoints` is condition (3).

## Main results

* `AlgebraicGeometry.Space.isFlatOverInDimensionsGEOnSomeChartDiagram_iff_hasSmallTrdeg`:
  **Stacks 0CWS**, the equivalence of (1) and (3).
* `AlgebraicGeometry.Space.isFlatOverInDimensionsGEOnEveryChartDiagram_iff_hasSmallTrdeg`:
  **Stacks 0CWS**, the equivalence of (2) and (3).
* `AlgebraicGeometry.Space.isFlatOverInDimensionsGE_iff_of_moduleIso` and its chartwise forms:
  the condition of Stacks 0CWT depends on the module only through its isomorphism class.
* `AlgebraicGeometry.Space.hasTrdegLtAtNonflatPoints_modulePullback_of_isPullback` and
  `AlgebraicGeometry.Space.isFlatOverInDimensionsGE_modulePullback_of_hasTrdegLt`:
  **Stacks 0CWS**, the base-change clause, the second of them concluding the condition of
  Stacks 0CWT itself.  The same clause with the condition of Stacks 0CWT on both sides is
  `AlgebraicGeometry.Space.isFlatOverInDimensionsGE_modulePullback_of_isPullback`.

## The base-change clause

The source lemma has a fourth assertion after the equivalence: *if this is true, then it remains
true after any base change `Y' ⟶ Y`.*  It is
`AlgebraicGeometry.Space.isFlatOverInDimensionsGE_modulePullback_of_hasTrdegLt`, with the
inverse image taken to be `AlgebraicGeometry.Space.modulePullback` of Stacks 03LU; it takes the
bound of condition (3) written out, so the clause is registered at a statement whose
hypotheses name none of the abbreviations introduced in this file, and
`AlgebraicGeometry.Space.isFlatOverInDimensionsGE_modulePullback_of_isPullback` restates it with
the condition of Stacks 0CWT on both sides for a consumer holding that form.

It is proved through condition (3), which mentions no chart, so the chart comparison the clause
would otherwise need does not arise.  The two inputs condition (3) needs are: non-flatness of
the inverse image must descend to non-flatness of `F`, and base change must not increase the
transcendence degree of a point over its image.  The second is part (2) of Stacks 04NS,
`AlgebraicGeometry.Space.transcendenceDegreeAt_le_of_isPullback`.  The first is **Stacks 05VW at
a point**, `AlgebraicGeometry.Space.mem_flatLocus_modulePullback_of_mem_flatLocus` of
`StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleBaseChangePoint.lean`, which reads part (1) of
Stacks 05VW — proved at a geometric point in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/FlatModuleBaseChange.lean` — at a
point of the point space.
It is also the input the source's own proof of this clause appeals to.

The hypotheses of the clause are the source's, read on the small étale site: quasi-coherence and
finite type of `F` there.  The inverse image inherits both, by Stacks 03GA and by Stacks 03DO
for the clause 03DL (5); and the chartwise forms of the two, which the equivalence above
consumes, follow for either module by
`AlgebraicGeometry.Space.isQuasicoherentOnCharts_of_isQuasicoherentOnSite` and
`AlgebraicGeometry.Space.isFiniteTypeOnCharts_of_isFiniteTypeOnSite` of
`library/AlgebraicSpaceTheory/FlatnessOnAlgebraicSpaces/Spaces/ChartRestrictionFromSite.lean`.  So
nothing about the
inverse image is assumed.

The chart route to the clause is still unavailable, and is not used: the base-changed morphism
has chart diagrams obtained from those of `f` by base change along a chart of `Y'`, and the
scheme-level base-change statement
`AlgebraicGeometry.IsFlatOverInDimensionsGE.of_isPullback` applies to them, but only once the two
modules on the base-changed source chart are identified, and the comparison that exists,
`AlgebraicGeometry.Space.restrictToChartSchemePullbackComparison`, is only a morphism and not an
isomorphism.

## Implementation notes

The commuting squares are `AlgebraicGeometry.Space.ChartDiagram`, as for
`AlgebraicGeometry.Space.IsFlatOver` of Stacks 05VV and for
`AlgebraicGeometry.Space.flatLocus` of Stacks 0DLR; the restriction of the module to the source
chart is `AlgebraicGeometry.Space.chartModule`, and non-flatness at a point of that chart is
`AlgebraicGeometry.Space.IsFlatOverAtOnChartDiagram`, condition (1) of Stacks 05VU.

The chartwise condition is written as the fibrewise dimension bound rather than as
`AlgebraicGeometry.IsFlatOverInDimensionsGE` itself, because the latter carries the hypotheses of
Stacks 0CWG as instance arguments, which on a chart are consequences of the hypotheses on `f` and
`F` rather than results of instance search;
`AlgebraicGeometry.Space.isFlatOverInDimensionsGEOnChartDiagram_iff` identifies the two once
those hypotheses are supplied.

Condition (3) is phrased with the flat locus `AlgebraicGeometry.Space.flatLocus` of Stacks 0DLR,
the some-chart form of flatness at a point of Stacks 05VV part (1), and with the transcendence
degree `AlgebraicGeometry.Space.HasTranscendenceDegreeAt` of Stacks 04NM, which specifies a
value in `ℕ∞` rather than producing one; the bound is therefore an existential over that value.
Both are chart-independent: the first by Stacks 05VU, available here as
`AlgebraicGeometry.Space.isFlatOverAtOnChartDiagram_iff_mem_flatLocus`, and the second by
Stacks 04NC, available as
`AlgebraicGeometry.Space.hasTranscendenceDegreeAt_pointsMap_iff`.  Those two chart comparisons
are the whole content of the passage between (1), (2) and the scheme-level dimension criterion
Stacks 0CWF, which is what the source's proof appeals to.

Quasi-coherence and finite type of the module are taken both on the small étale site, which is
what Stacks 05VU consumes, and chartwise, which is what Stacks 0CWF consumes, exactly as in
`library/AlgebraicSpaceTheory/FlatnessOnAlgebraicSpaces/Spaces/FlatFiniteTypeModuleFibre.lean`.

Condition (1) asks both vertical arrows of the square to be surjective, as the source does;
surjectivity is `AlgebraicGeometry.Space.IsSurjective` of Stacks 03ME, surjectivity of the map
on points.  A square with both charts surjective exists by Tag 02X1.

## References

* [Stacks Project, Tag 0CWS](https://stacks.math.columbia.edu/tag/0CWS)
* [Stacks Project, Tag 0CWG](https://stacks.math.columbia.edu/tag/0CWG)
* [Stacks Project, Tag 0CWF](https://stacks.math.columbia.edu/tag/0CWF)
* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The condition on one commuting square of charts -/

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Reading the two chart-independent invariants on a chart -/

variable {Xs Ys : AlgebraicSpaces B S hS}

/-- A commuting square of étale scheme charts with both charts surjective exists, by Tag 02X1
applied to a surjective étale atlas of the target. -/
theorem exists_surjective_chartDiagram (f : Xs ⟶ Ys) :
    ∃ d : ChartDiagram B S hS Xs.1 Ys.1 f.hom,
      IsSurjective B S hS d.U.obj.hom ∧ IsSurjective B S hS d.V.obj.hom := by
  obtain ⟨V₀, b, hbSurjective, hbEtale⟩ := Ys.2.exists_atlas
  obtain ⟨U₀, a, g, hcomm, haSurjective, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS Xs.2 Ys.2 f.hom V₀ b hbSurjective hbEtale
  exact ⟨{ U := ⟨CostructuredArrow.mk a, haEtale⟩, V := ⟨CostructuredArrow.mk b, hbEtale⟩
           g := g, comm := hcomm },
    (surjective_iff_surjective_pointsMap B S hS Xs.1 Xs.2 U₀ a).mp haSurjective,
    (surjective_iff_surjective_pointsMap B S hS Ys.1 Ys.2 V₀ b).mp hbSurjective⟩

end AlgebraicGeometry.Space

end
