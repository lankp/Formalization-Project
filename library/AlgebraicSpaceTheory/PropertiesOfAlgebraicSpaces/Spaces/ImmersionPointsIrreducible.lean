/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteOverAlgClosedFieldConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding

/-!
# Irreducibility of the points of an immersed subspace

## Main results

* `AlgebraicGeometry.Space.preirreducibleSpace_points_of_isPreirreducible_range_pointsMap`: the
  space of points of the source of an immersion is preirreducible if its image is.

## References

* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- The source of a topological embedding with preirreducible image is preirreducible. -/
private theorem preirreducibleSpace_of_isEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {g : α → β} (hg : Topology.IsEmbedding g)
    (h : IsPreirreducible (Set.range g)) : PreirreducibleSpace α :=
  let : PreirreducibleSpace (Set.range g) := Subtype.preirreducibleSpace h
  hg.toHomeomorph.symm.surjective.preirreducibleSpace hg.toHomeomorph.symm.continuous

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The space of points of the source of an immersion of algebraic spaces is preirreducible if its
image is. -/
theorem preirreducibleSpace_points_of_isPreirreducible_range_pointsMap
    (hX : IsAlgebraicSpace B S hS X) (i : Z ⟶ X) (hi : IsImmersion B S hS i)
    (h : IsPreirreducible (Set.range (pointsMap B S hS Z i))) :
    PreirreducibleSpace (points B S hS Z) :=
  preirreducibleSpace_of_isEmbedding
    (isEmbedding_pointsMap_of_isImmersion B S hS hX i hi) h

end AlgebraicGeometry.Space
