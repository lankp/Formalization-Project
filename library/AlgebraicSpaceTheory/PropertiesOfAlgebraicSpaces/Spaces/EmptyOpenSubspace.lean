/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EmptyOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition

/-!
# The empty open subspace

An open subspace of an algebraic space without points is the sheafification of the empty subfunctor.

## Main results

* `AlgebraicGeometry.Space.openSubspaceOfPoints_univ`,
  `AlgebraicGeometry.Space.openSubspaceOfPoints_empty`: the subspaces given by all points and by no
  points.
* `AlgebraicGeometry.Space.range_pointsMap_ι_sheafify_bot`: the sheafification of the empty
  subfunctor has no points.
* `AlgebraicGeometry.Space.isOpenSubspace_sheafify_bot`: it is an open subspace of an algebraic
  space.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The subfunctor given by the set of all points is the whole presheaf. -/
theorem openSubspaceOfPoints_univ :
    openSubspaceOfPoints B S hS F Set.univ = ⊤ := by
  ext A x
  simp [mem_openSubspaceOfPoints_iff]

/-- The subfunctor given by the empty set of points is the sheafification of the empty subfunctor.
-/
theorem openSubspaceOfPoints_empty :
    openSubspaceOfPoints B S hS F (∅ : Set (points B S hS F)) =
      (⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS) := by
  have h := inf_openSubspaceOfPoints_eq_sheafify_bot B S hS (F := F)
    (∅ : Set (points B S hS F))
  rwa [Set.compl_empty, openSubspaceOfPoints_univ, top_inf_eq] at h

/-- The image on points of the sheafification of the empty subfunctor is empty. -/
theorem range_pointsMap_ι_sheafify_bot :
    Set.range (pointsMap B S hS
        (((⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS))).toFunctor
      ((⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS)).ι) = ∅ := by
  rw [← openSubspaceOfPoints_empty B S hS F]
  exact range_pointsMap_ι_openSubspaceOfPoints B S hS (F := F)
    (∅ : Set (points B S hS F))

/-- The space of points of the sheafification of the empty subfunctor is empty. -/
theorem isEmpty_points_sheafify_bot :
    IsEmpty (points B S hS
      ((⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS)).toFunctor) :=
  Set.range_eq_empty_iff.1 (range_pointsMap_ι_sheafify_bot B S hS F)

/-- The sheafification of the empty subfunctor is an open subspace of an algebraic space. -/
theorem isOpenSubspace_sheafify_bot (hF : IsAlgebraicSpace B S hS F) :
    IsOpenSubspace B S hS ((⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS)) := by
  rw [← openSubspaceOfPoints_empty B S hS F]
  exact isOpenSubspace_openSubspaceOfPoints B S hS hF (∅ : Set (points B S hS F)) isOpen_empty

end AlgebraicGeometry.Space

end
