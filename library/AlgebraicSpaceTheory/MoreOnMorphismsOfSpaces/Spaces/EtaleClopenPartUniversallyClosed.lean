/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleClopenPartUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.EtaleClopenPart
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedImage

/-!
# The open-and-closed part cut out by an étale morphism is universally closed over the base

`library/AlgebraicSpaceTheory/MoreOnMorphismsOfSpaces/Spaces/EtaleClopenPart.lean` produces the two
pieces
`W ⨿ V` of Stacks 082H from a morphism `z : Z ⟶ P` which is étale onto `P` and finite over
the base `k₁ : P ⟶ Zu`: the piece `V` is the open-and-closed subspace cut out by the image of
`|Z|`, and `W` is the one cut out by its complement. It stops short of the remaining clause of
Stacks 082H, that `V ⟶ Zu` be finite.

This file supplies the *universally closed* half of that clause, unconditionally. The morphism
`z` factors through `V`, surjectively on points, and `z ≫ k₁` is universally closed because it
is finite; so `V.ι ≫ k₁` is universally closed by the first assertion of Stacks 08AJ
(`AlgebraicGeometry.Space.universallyClosed_of_isSurjective`).

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.isSurjective_lift_openSubspaceOfPoints_range`: the factorisation of
  a morphism through the open subspace cut out by the image of its points is surjective on
  points.

## Implementation notes

What is still missing from the conclusion of Stacks 082H is *affineness* of `V ⟶ Zu`, not its
universal closedness. The source obtains finiteness by presenting `V` as the quotient of `Z`
by the étale equivalence relation `Z ×_V Z` and invoking Tag 03BM to see that `V` is an affine
scheme; Tag 03GN then gives properness of `V ⟶ Zu` and Tag 01WN finiteness. Of those three
tags, 03GN is the one this file removes from the critical path: its space-level form is Tag
08AJ, which applies to `V` without knowing that `V` is a scheme, so the universally closed
half of properness needs no affineness at all. Tags 03BM and 01WN remain.

Nothing here carries the tag 082H. The hypotheses are an étale morphism onto `P` which is
finite over the base and two conditions on points; none of them is an existential, and none
contains any part of the conclusion — the finiteness hypothesis is on `z ≫ k₁`, out of `Z`,
while the conclusion speaks of `V.ι ≫ k₁`, out of the image of `Z`. What 082H asserts and this
file does not prove is the *existence* of such a `z` after an étale base change, which is
steps 1 to 5 of the source proof.

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03GN](https://stacks.math.columbia.edu/tag/03GN)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
* [Stacks Project, Tag 08AJ](https://stacks.math.columbia.edu/tag/08AJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The factorisation through the subspace cut out by the image -/

/-- **The factorisation of a morphism through the subspace cut out by the image of its points
is surjective on points.** A morphism `z : Z ⟶ P` of presheaves on the big fppf site of `S`
factors through the subfunctor of `P` cut out by the image of `|Z|`
(`AlgebraicGeometry.Space.range_le_openSubspaceOfPoints_range_pointsMap`), and the resulting
morphism is surjective on points.

The point set of that subfunctor is exactly the image of `|Z|`, so a point of it is the image
of a point of `|Z|`; the inclusion is a monomorphism, hence injective on points, which turns
that equality of images into surjectivity of the factorisation. -/
theorem isSurjective_lift_openSubspaceOfPoints_range
    {Z P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (z : Z ⟶ P) :
    IsSurjective B S hS
      (Subfunctor.lift z (range_le_openSubspaceOfPoints_range_pointsMap z)) := by
  intro v
  have hmem : pointsMap B S hS
      (openSubspaceOfPoints B S hS P (Set.range (pointsMap B S hS Z z))).toFunctor
      (openSubspaceOfPoints B S hS P (Set.range (pointsMap B S hS Z z))).ι v
      ∈ Set.range (pointsMap B S hS Z z) :=
    (range_pointsMap_ι_openSubspaceOfPoints B S hS
      (Set.range (pointsMap B S hS Z z))).le ⟨v, rfl⟩
  obtain ⟨ζ, hζ⟩ := hmem
  refine ⟨ζ, pointsMap_injective_of_mono B S hS
    (openSubspaceOfPoints B S hS P (Set.range (pointsMap B S hS Z z))).ι ?_⟩
  rw [← pointsMap_comp_apply, Subfunctor.lift_ι, hζ]

end AlgebraicGeometry.Space

end
