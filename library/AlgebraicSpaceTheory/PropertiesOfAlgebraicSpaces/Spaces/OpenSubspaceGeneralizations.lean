/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceGeneralizations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactTopology

/-!
# Generalizations in an open subspace of an algebraic space

An open subset of a topological space contains every generalization of each of its points, so
the generalizations of a point of an open subspace of an algebraic space are exactly the
generalizations of its image in the ambient space. Consequently those generalizations may be
computed inside any open subspace containing the point, and such an open subspace can always
be chosen quasi-compact, because the quasi-compact open neighbourhoods of a point are a
fundamental system.

## Implementation notes

The specialization relation is Mathlib's `Specializes`, written `x' ⤳ x`, on the space of
points of Tag 03BU with the topology of Tag 03BX; `AlgebraicGeometry.Space.pointTopology` is a
definition rather than an instance and is made a local instance here.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 04NN](https://stacks.math.columbia.edu/tag/04NN)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- An open immersion of schemes is an immersion, as an inequality of morphism properties. -/
private theorem isOpenImmersion_le_isImmersion :
    (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) ≤
      (@AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ f (_ : AlgebraicGeometry.IsOpenImmersion f) ↦ inferInstance

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open immersion of algebraic spaces over `S` is an immersion. -/
theorem isImmersion_of_isOpenImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsOpenImmersion B S hS f) : IsImmersion B S hS f :=
  MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage _ isOpenImmersion_le_isImmersion) _ hf

end AlgebraicGeometry.Space

end
