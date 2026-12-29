/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeOpenChartCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleEssentiallySmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.SitesAndSheaves.SlicePost.MorphismOfSitesGeneral
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp

/-!
# One chart of the source covers the base change of every Zariski open of a chart

Let `f : Y ⟶ X` be a morphism of algebraic spaces, let `V` be an étale scheme chart of `X` and
let `W` be an étale scheme chart of `Y` covering the base change `Y ×_X V` — the chart Tag 03H7
produces for `V`.  For a Zariski open `O` of the chart's scheme, `Y ×_X openChart V O` is the
base change of the smaller chart, and Tag 03H7 applied to *it* would produce an unrelated chart
of `Y`.  This file shows that no new chart is needed: the open subscheme of `chartScheme W` that
the induced morphism `chartScheme W ⟶ chartScheme V` pulls `O` back to already covers
`Y ×_X openChart V O`, for *every* `O`.

That is the quantifier order the containment obligation of Stacks 081V needs.  A bound on the
sections of `f_* 𝒪_Y` over `openChart V O` obtained from Tag 03H7 alone is indexed by the chart
Tag 03H7 chose for `O`, so the bounds over the `#(chartScheme V).affineOpens`-many opens are
bounded by no single cardinal — taking their supremum would need the cofinality of the cutoff,
which `AlgebraicGeometry.BigFppfSite.aleph0_lt_cutoff_cof` does not supply.  Here one chart `W`
serves all of them, and every bound is a bound by `chartScheme W`, whose open subschemes are no
larger.

## Main definitions

* `AlgebraicGeometry.Space.chartBaseChangeChartHom` and
  `AlgebraicGeometry.Space.chartBaseChangeSchemeMap` are the morphism of the big fppf category
  over `S` and the morphism of schemes `chartScheme W ⟶ chartScheme V` induced by a morphism
  `W ⟶ Y ×_X V` of the spaces-étale site.
* `AlgebraicGeometry.Space.chartBaseChangeOpenChartHom` is the morphism from the open chart of
  `W` cut out by the preimage of `O` to the base change `Y ×_X openChart V O`.

## Implementation notes

The cartesian square is assembled from two squares that are already available.  The lower one is
`AlgebraicGeometry.Space.spacesBaseChange_naturality_isPullback`: naturality of the cartesian
projection of Tag 03G2 is itself cartesian, so `Y ×_X openChart V O` is the fibre product of
`openChart V O` with `Y ×_X V` over `V`.  The outer one is the Zariski square
`O ×_{chartScheme V} chartScheme W = chartBaseChangeSchemeMap ⁻¹ᵁ O`, which is
`AlgebraicGeometry.isPullback_morphismRestrict` read successively through
`AlgebraicGeometry.BigFppfOver.toScheme` (which preserves and reflects fibre products),
`CategoryTheory.yoneda` and the inclusion of the algebraic spaces into presheaves.  Cancelling
the lower square out of the outer one is `CategoryTheory.IsPullback.of_bot`, and the result is
read in the spaces-étale site by `AlgebraicGeometry.Space.isPullback_of_toSpaces`.

Nothing here needs `f` to be relatively representable, and nothing is assumed of `W` beyond the
morphism to the base change: the covering hypothesis is used only in the last step, where
surjectivity on points passes to the base change by Tag 03MH.

No `stacks` attribute is carried.  The statement is not a clause of any tag: Tag 03H7 asserts
the existence of a covering chart for a single object of the spaces-étale site, and the content
here is that one such chart can be reused along a family of Zariski opens.  It is the
containment obligation this library's big-site convention adds.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (V : SmallEtale B S hS X.1)
    {W : SmallEtale B S hS Y.1}
    (g : (comparisonFunctor B S hS Y).obj W ⟶ chartBaseChange B S hS f V)

/-! ### The open chart of the covering chart cut out by a Zariski open -/

variable (O : (chartScheme V).Opens)

variable {B S hS} in
/-- **An open of an object of the big fppf site, its preimage along a morphism and the
restriction of that morphism between them form a cartesian square.**  This is
`AlgebraicGeometry.isPullback_morphismRestrict`, the functor to schemes preserving fibre
products and reflecting isomorphisms.

Nothing about charts enters: it is a statement about the open subobjects of
`AlgebraicGeometry.Space.openSub` and an arbitrary morphism `σ` of the big fppf category
over `S`.  Applied to the chart morphism induced by a morphism to a base change it is the
Zariski square `O ×_{chartScheme V} chartScheme W = chartBaseChangeSchemeMap ⁻¹ᵁ O` below;
applied to the cartesian projection of a base-changed chart it is the interchange of chart
base change with Zariski opens of
`StacksFrontier.AlgebraicGeometry.Spaces.ChartBaseChangeOpenInterchange`. -/
theorem isPullback_openSubHomOfRestrict {A A' : BigFppfOver B S hS} (σ : A' ⟶ A)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    IsPullback (openSubHom A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O))
      (openSubHomOfRestrict σ O) σ (openSubHom A O) := by
  have _ : ReflectsLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  refine IsPullback.of_map_of_faithful (BigFppfOver.toScheme B S hS) ?_
  rw [toScheme_map_openSubHom, toScheme_map_openSubHom]
  exact (isPullback_morphismRestrict ((BigFppfOver.toScheme B S hS).map σ) O).flip

end AlgebraicGeometry.Space

end
