/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/AlgebraicSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Contains
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.RestrictionDatum
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Shrink
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesAlgebraicSpace

/-!
# The relative Proj functor is an algebraic space

Let `𝒜` be the graded algebra of a relative Proj situation on `X`.  The functor `F` of quadruples
`(d, f, ℒ, ψ)` is an algebraic space, and `Z ×_X F = Proj_Z(g^*𝒜)` for each scheme point `g : Z ⟶ X`
(Stacks 084B).

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation.relativeProjFunctor`: the functor `F`.
* `AlgebraicGeometry.Space.RelativeProjSituation.relativeProjπ`: the morphism `F ⟶ X`.
* `AlgebraicGeometry.Space.RelativeProjSituation.relativeProjPoints`: the relative Proj at each
  scheme point.

## Main results

* `AlgebraicGeometry.Space.RelativeProjSituation.isAlgebraicSpace_relativeProjFunctor`: `F` is an
  algebraic space.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
-/

@[expose] public noncomputable section

universe u m

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace AlgebraicGeometry.Space

namespace RelativeProjSituation

variable (s : RelativeProjSituation.{u, m})

/-- The graded algebras `f^*𝒜` at the scheme points `f` of `X`, with their restriction maps. -/
def quadrupleRestriction :
    GradedAlgebraRestriction
      (GradedAlgebraPoints.ofQuasicoherentFamily s.shrink.pointAlgebra) :=
  s.shrink.gradedAlgebraRestriction

/-- **Stacks 084A.**  The functor `F`: its value on a quasi-compact scheme `T` is the set of
quadruples `(d, f, ℒ, ψ)` up to equivalence, and on a general `T` the limit over the quasi-compact
schemes over `T`. -/
@[stacks 084A]
def relativeProjFunctor : (BigFppfOver s.site s.base s.containsBase)ᵒᵖ ⥤ Type u :=
  s.quadrupleRestriction.quadrupleSpace
    s.shrink.contains_relativeProj_pointAlgebra s.space.property.isSheaf

/-- The morphism `F ⟶ X`, which maps `(d, f, ℒ, ψ)` to `f`. -/
def relativeProjπ : s.relativeProjFunctor ⟶ s.space.1 :=
  s.quadrupleRestriction.quadrupleSpaceπ
    s.shrink.contains_relativeProj_pointAlgebra s.space.property.isSheaf

/-- **Stacks 084B, first assertion.**  The functor `F` is an algebraic space. -/
@[stacks 084B "first assertion"]
theorem isAlgebraicSpace_relativeProjFunctor :
    IsAlgebraicSpace s.site s.base s.containsBase s.relativeProjFunctor :=
  s.quadrupleRestriction.isAlgebraicSpace_quadrupleSpace
    s.shrink.contains_relativeProj_pointAlgebra s.space.property

/-- **Stacks 084B, second assertion.**  For each scheme point `g : Z ⟶ X`, a cartesian square
identifies `Z ×_X F` with the relative Proj of `g^*𝒜`. -/
@[stacks 084B "second assertion"]
def relativeProjPoints : RelativeProjPoints s.site s.base s.containsBase s.relativeProjπ :=
  s.quadrupleRestriction.quadrupleRelativeProjPoints
    s.shrink.contains_relativeProj_pointAlgebra s.space.property.isSheaf

/-- The graded algebra of `relativeProjPoints` at a scheme point `g` is `g^*𝒜`. -/
@[simp] theorem relativeProjPoints_algebra (T : BigFppfOver s.site s.base s.containsBase)
    (g : yoneda.obj T ⟶ s.space.1) :
    s.relativeProjPoints.algebra T g = s.shrink.pointAlgebra T g :=
  rfl

end RelativeProjSituation

end AlgebraicGeometry.Space

end
