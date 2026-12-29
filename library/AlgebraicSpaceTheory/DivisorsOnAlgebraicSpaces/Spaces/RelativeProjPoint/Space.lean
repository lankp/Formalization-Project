/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/Space.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.AlgebraicSpace

/-!
# The relative homogeneous spectrum of a graded algebra on an algebraic space

In Situation 0849 the relative Proj `π : Proj_X(𝒜) ⟶ X` is the algebraic space `F` of
Stacks 084B over `X` (Stacks 084C). Its base change along a scheme point `g : Z ⟶ X` is
`Proj_Z(g^*𝒜)`, and on a surjective étale presentation `(U, R)` of `X` the relative Projs
`P_U = Proj_U(𝒜_U)` and `P_R = Proj_R(𝒜_R)` form an étale presentation of `Proj_X(𝒜)`.

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation.Proj`: the algebraic space `Proj_X(𝒜)`.
* `AlgebraicGeometry.Space.RelativeProjSituation.π`: its structure morphism to `X`.

## References

* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

universe u m

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

namespace RelativeProjSituation

variable (s : RelativeProjSituation.{u, m})

/-- The relative homogeneous spectrum `Proj_X(𝒜)` of a quasi-coherent graded `𝒪_X`-algebra on
an algebraic space `X` over `S`: the algebraic space `F` of Stacks 084B, the functor of
quadruples, with structure morphism `π`. -/
@[stacks 084C "Proj_X(A): the algebraic space F of Tag 084B, with structure morphism pi"]
def Proj : AlgebraicSpaces s.site s.base s.containsBase :=
  ⟨s.relativeProjFunctor, s.isAlgebraicSpace_relativeProjFunctor⟩

/-- The structure morphism `π : Proj_X(𝒜) ⟶ X` of the relative Proj. -/
@[stacks 084C "the structure morphism pi : Proj_X(A) -> X"]
def π : s.Proj ⟶ s.space :=
  ObjectProperty.homMk s.relativeProjπ

section BaseChange

/-- The pullback of `π` along a scheme point exists, as a local instance: since Mathlib v4.35.0,
instance search for this `HasPullback` in the presheaf category times out. -/
local instance hasPullback_π (Z : BigFppfOver s.site s.base s.containsBase)
    (g : yoneda.obj Z ⟶ s.space.1) : HasPullback s.π.hom g :=
  (s.relativeProjPoints.isPullback Z g).hasPullback

/-- The same instance for `s.relativeProjπ`, the underlying morphism of `π`. -/
local instance hasPullback_relativeProjπ (Z : BigFppfOver s.site s.base s.containsBase)
    (g : yoneda.obj Z ⟶ s.space.1) : HasPullback s.relativeProjπ g :=
  (s.relativeProjPoints.isPullback Z g).hasPullback

end BaseChange

end RelativeProjSituation

end AlgebraicGeometry.Space

end
