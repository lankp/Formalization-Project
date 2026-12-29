/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CutoffBoundedNoetherianApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.CutoffBoundedSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ElementaryChartWSystem
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.CardinalBound

/-!
# Absolute Noetherian approximation indexed below the cutoff

We bound the size of the index set in absolute Noetherian approximation, Stacks 07SU: provided
the W-systems are given over approximations of the open part indexed below the cutoff
(`AlgebraicGeometry.Space.ElementaryChart.HasCutoffBoundedWSystems`), every quasi-compact
quasi-separated algebraic space over `Spec ℤ` has a Noetherian approximation indexed below the
cutoff, whose system is then bounded by the cutoff
(`AlgebraicGeometry.Space.IsCutoffBoundedSystem`). We deduce forms of Stacks 0A0X whose inputs
about Stacks 07SU are these W-systems.

The bound is below the cutoff, not below its cofinality: the latter is impossible for the system
of Stacks 07SU, since `Spec F` for a field `F` of size the cofinality of the cutoff is no limit of
a countable system of schemes of finite type over `ℤ`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 07RN](https://stacks.math.columbia.edu/tag/07RN)
* [Stacks Project, Tag 0A0X](https://stacks.math.columbia.edu/tag/0A0X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {hZ : B.Contains (⊤_ Scheme.{u})}

local notation "F" => BigFppfOver.toScheme B (⊤_ Scheme) hZ

end AlgebraicGeometry.Space

end
