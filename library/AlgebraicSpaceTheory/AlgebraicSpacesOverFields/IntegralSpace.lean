/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import Preliminaries.Tags.Attribute

/-!
# Integral Noetherian algebraic spaces

An algebraic space is integral if it is reduced and decent and its space of points is irreducible
(Stacks, Tag 0AD4).  A Noetherian algebraic space is decent, so for it the second condition can be
left out.

## Main results

* `AlgebraicGeometry.Space.isIntegralSpace_iff_of_isNoetherian`: a Noetherian algebraic space is
  integral if and only if it is reduced and its space of points is irreducible.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Remark 3.7.
* [Stacks] The Stacks Project, Tags 0AD3 and 0AD4.

## Tags

integral, Noetherian, decent, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- **Remark 3.7**: a Noetherian algebraic space `X` is integral if and only if it is reduced and
`|X|` is irreducible.  Noetherian algebraic spaces are decent by AxiomMath's
`isDecentSpace_of_isNoetherian`.

Source statement: Recall that a Noetherian algebraic space $X$ being integral is equivalent to $X$
being reduced and $|X|$ irreducible \cite[\href{https://stacks.math.columbia.edu/tag/0AD3}{Tag
0AD3}]{StacksProject}. -/
@[paper Lan26g "3.7"]
theorem isIntegralSpace_iff_of_isNoetherian {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherian B S hS B.contains_terminal X.1) :
    IsIntegralSpace B S hS X.1 ↔
      HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y) ∧
        IrreducibleSpace (points B S hS X.1) :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, isDecentSpace_of_isNoetherian B S hS B.contains_terminal X.2
    hX, h.2⟩⟩

end AlgebraicGeometry.Space
