/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/Space.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.AlgebraicSpace

/-!
# The relative Proj of a graded algebra on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation.Proj`: the relative Proj, as an algebraic space.
* `AlgebraicGeometry.Space.RelativeProjSituation.π`: its structure morphism.

## References

* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

universe u m

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

namespace RelativeProjSituation

variable (s : RelativeProjSituation.{u, m})

/-- **Stacks 084C.**  The relative Proj of the graded algebra on `X`: the functor of quadruples. -/
@[stacks 084C]
def Proj : AlgebraicSpaces s.site s.base s.containsBase :=
  ⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩

/-- The structure morphism of the relative Proj. -/
@[stacks 084C "the structure morphism"]
def π : s.Proj ⟶ s.space :=
  ObjectProperty.homMk s.relativeProjπ

end RelativeProjSituation

end AlgebraicGeometry.Space

end
