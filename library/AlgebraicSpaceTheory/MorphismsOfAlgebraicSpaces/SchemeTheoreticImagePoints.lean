/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticImagePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace

/-!
# Points of the scheme-theoretic image

The points of the scheme-theoretic image of a morphism of algebraic spaces form a closed set that
contains the closure of the image. If the source has no points, then neither has the
scheme-theoretic image.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 04CD](https://stacks.math.columbia.edu/tag/04CD)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 0830](https://stacks.math.columbia.edu/tag/0830)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The sheafification of the bottom subfunctor of an algebraic space is a closed subspace, the
empty one. -/
theorem isClosedSubspace_sheafify_bot (hY : IsAlgebraicSpace B S hS Y) :
    IsClosedSubspace B S hS ((⊥ : Subfunctor Y).sheafify (BigFppfOver.topology B S hS)) := by
  rw [← openSubspaceOfPoints_empty B S hS Y]
  exact isClosedSubspace_openSubspaceOfPoints B S hS hY _ isOpen_empty isClosed_empty

/-- If the source of a morphism has no points, then its scheme-theoretic image is contained in the
empty closed subspace. -/
theorem schemeTheoreticImageSubfunctor_le_sheafify_bot_of_isEmpty_points
    (f : X ⟶ Y) (hY : IsAlgebraicSpace B S hS Y) (hX : IsEmpty (points B S hS X)) :
    schemeTheoreticImageSubfunctor B S hS f ≤
      (⊥ : Subfunctor Y).sheafify (BigFppfOver.topology B S hS) := by
  refine schemeTheoreticImageSubfunctor_le B S hS f (isClosedSubspace_sheafify_bot B S hS hY) ?_
  have h := range_le_openSubspaceOfPoints_range_pointsMap f
  rwa [Set.range_eq_empty_iff.2 hX, openSubspaceOfPoints_empty B S hS Y] at h

/-- A subfunctor contained in the empty closed subspace has no points. -/
theorem range_pointsMap_ι_eq_empty_of_le_sheafify_bot {Z : Subfunctor Y}
    (hZ : Z ≤ (⊥ : Subfunctor Y).sheafify (BigFppfOver.topology B S hS)) :
    Set.range (pointsMap B S hS Z.toFunctor Z.ι) = ∅ := by
  have h := range_pointsMap_ι_subset_of_le B S hS hZ
  rwa [range_pointsMap_ι_sheafify_bot B S hS Y, Set.subset_empty_iff] at h

end AlgebraicGeometry.Space

end
