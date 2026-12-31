/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartSchemeSiteLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule

/-!
# Finite limits in the slice of the small étale site at a chart

Let `X` be an étale chart of an algebraic space `F`. The functor from the charts over `X` to the
schemes over the scheme of `X` preserves finite limits. This is condition (2) of Stacks 00WV for
this functor.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.preservesFiniteLimits_sliceToOver`

## References

* [Stacks Project, Tag 00WV](https://stacks.math.columbia.edu/tag/00WV)
* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (X : SmallEtale B S hS F)

/-- The functor from the charts over `X` to the schemes over the scheme of `X` preserves the
terminal object. -/
noncomputable instance preservesTerminal_sliceToOver :
    PreservesLimitsOfShape (Discrete.{0} PEmpty) (sliceToOver B S hS F X) := by
  refine CategoryTheory.Functor.preservesLimitsOfShape_pempty_of_isTerminal _
    (Over.mkIdTerminal (X := X)) ?_
  simpa [sliceToOver] using Over.mkIdTerminal (X := chartScheme X)

/-- The functor from the charts over `X` to the schemes over the scheme of `X` preserves finite
limits. -/
noncomputable instance preservesFiniteLimits_sliceToOver :
    PreservesFiniteLimits (sliceToOver B S hS F X) :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end AlgebraicGeometry.Space.SmallEtale

/-- The category of charts over an étale chart `U` of an algebraic space has finite limits. -/
theorem AlgebraicGeometry.Space.hasFiniteLimits_overChart (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (U : SmallEtale B S hS F) :
    HasFiniteLimits (Over U) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
