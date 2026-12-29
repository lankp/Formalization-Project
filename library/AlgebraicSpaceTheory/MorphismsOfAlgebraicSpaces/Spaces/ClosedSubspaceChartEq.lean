/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceChartEq.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import Preliminaries.SetTheory.Monomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion

/-!
# Closed subspaces agreeing on one surjective étale chart

Two closed subspaces of an algebraic space `X` are equal as soon as their base changes to one
surjective étale scheme chart `W ⟶ X` cut out the same ideal sheaf of `W`; and two closed
immersions into `X` with the same image are isomorphic over `X`.  These are the two steps by which
an equality of closed subspaces is reduced to schemes.

## Main results

* `AlgebraicGeometry.Space.closedSubspaceOfIsClosedImmersion`: the image of a closed immersion
  of algebraic spaces, as a closed subspace.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The image of a closed immersion of algebraic spaces, as a closed subspace. -/
def closedSubspaceOfIsClosedImmersion {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) : ClosedSubspaces B S hS X.1 :=
  ⟨Subfunctor.range i.hom, isClosedSubspace_range_of_isClosedImmersion B S hS i.hom Z.2 hi⟩

end AlgebraicGeometry.Space
