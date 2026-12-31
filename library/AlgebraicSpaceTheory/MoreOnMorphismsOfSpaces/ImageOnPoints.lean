/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleClopenPartUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage

/-!
# Morphisms that are surjective on points

## Main results

* `isSurjective_lift_openSubspaceOfPoints_range`: a morphism maps surjectively on points to the
  subspace of the points in its image.
* `isSurjective_of_isIso`: an isomorphism is surjective on points.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- Let `z : Z ⟶ P` be a morphism, and `P'` the subspace of `P` on the image of `|Z|`.  Then
`Z ⟶ P'` is surjective on points. -/
theorem isSurjective_lift_openSubspaceOfPoints_range (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {Z P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (z : Z ⟶ P) :
    IsSurjective B S hS
      (Subfunctor.lift z (range_le_openSubspaceOfPoints_range_pointsMap z)) := by
  intro v
  obtain ⟨w, hw⟩ := (range_pointsMap_ι_openSubspaceOfPoints B S hS
    (Set.range (pointsMap B S hS Z z))).le ⟨v, rfl⟩
  refine ⟨w, pointsMap_injective_of_mono B S hS (openSubspaceOfPoints B S hS P _).ι ?_⟩
  rw [← pointsMap_comp_apply, Subfunctor.lift_ι, hw]

/-- An isomorphism of algebraic spaces is surjective on points. -/
theorem isSurjective_of_isIso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) [IsIso f] : IsSurjective B S hS f :=
  fun y ↦ ⟨pointsMap B S hS Y (inv f) y, by
    rw [← pointsMap_comp_apply, IsIso.inv_hom_id, pointsMap_id, id_eq]⟩

end AlgebraicGeometry.Space
