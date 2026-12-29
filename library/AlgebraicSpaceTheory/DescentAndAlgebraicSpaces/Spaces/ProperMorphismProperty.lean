/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperMorphismProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Fpqc.UniversallyClosed
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget

/-!
# Properness as a morphism property of algebraic spaces

`AlgebraicGeometry.Space.IsProper` (**Stacks 03ZM**) is a predicate on a morphism of fppf
sheaves. The relative properties of **Stacks 03YK** and their permanence results — Stacks 045B
for composition, Stacks 045C for base change — are stated instead for a
`CategoryTheory.MorphismProperty` on the category `AlgebraicGeometry.AlgebraicSpaces` of
algebraic spaces over `S`, so that stability and locality are carried as instances. This module
names that property, records its two stability instances, and proves the descent statement that
the composition result consumes.

The descent statement is **not** locality at the target for the fpqc precoverage, which for
properness is Stacks 0422 and is not available: its separatedness half is Stacks 0421, whose
input Stacks 0420 rests on Stacks 041Z. What Stacks 045B
actually uses is strictly weaker: descent along *one surjective étale scheme chart* of the
target. For each of the three conjuncts of properness that is available unconditionally —
separatedness by `AlgebraicGeometry.Space.isSeparated_of_etaleChart`, which is étale descent of
closed immersions and needs no fpqc statement at all, and being of finite type and universally
closed by their fpqc locality, Stacks 041U and Stacks 041O, transported to the fppf precoverage.
So the chart descent holds with no hypothesis, and properness is spelled out here rather than
assembled at each use site.

## Main definitions

* `AlgebraicGeometry.Space.properProperty`: properness as a `MorphismProperty` on the
  category of algebraic spaces over `S`.

## Main results

* `AlgebraicGeometry.Space.properMorphismProperty_isStableUnderBaseChange`: **Stacks 04WP** at
  the packaged spelling.

## Implementation notes

The three conjuncts are discharged in the two different ways the library makes available, and
the passage between them is
`AlgebraicGeometry.Space.prop_pullbackSnd_homMk_iff`. Being of finite type and universal
closedness are tested through `AlgebraicGeometry.Space.prop_iff_pullbackSnd_atlas`, which speaks
about the chosen pullback in the category of algebraic spaces and wants locality at the *fppf*
precoverage; it is supplied from the fpqc instance by
`CategoryTheory.MorphismProperty.IsLocalAtTarget.of_le` at
`AlgebraicGeometry.Space.fppfPrecoverage_le_fpqcPrecoverage`, which is the explicit transport
the implementation notes of
`AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison` ask for
rather than a global instance. Separatedness has no locality instance at any precoverage, and is
instead tested through `AlgebraicGeometry.Space.isSeparated_of_etaleChart`, which speaks about
the presheaf-level pullback; `prop_pullbackSnd_homMk_iff` at properness converts the hypothesis
once and all three conjuncts are then read off it.

## References

* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
* [Stacks Project, Tag 041O](https://stacks.math.columbia.edu/tag/041O)
* [Stacks Project, Tag 041U](https://stacks.math.columbia.edu/tag/041U)
* [Stacks Project, Tag 0422](https://stacks.math.columbia.edu/tag/0422)
* [Stacks Project, Tag 045B](https://stacks.math.columbia.edu/tag/045B)
* [Stacks Project, Tag 04WP](https://stacks.math.columbia.edu/tag/04WP)
* [Stacks Project, Tag 04XY](https://stacks.math.columbia.edu/tag/04XY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 04WP** at the packaged spelling: properness, as a morphism property of algebraic
spaces over `S`, is stable under base change. -/
instance properMorphismProperty_isStableUnderBaseChange :
    (properProperty B S hS).IsStableUnderBaseChange :=
  isProper_isStableUnderBaseChange B S hS

end AlgebraicGeometry.Space

end
