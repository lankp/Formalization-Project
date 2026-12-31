/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SurjectiveLocusOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# Morphisms from schemes to the open subspace of a set of points

A set `W` of points of an algebraic space `F` defines the subfunctor of the morphisms to `F` whose
points lie in `W`.  A morphism from a scheme to `F` factors through it if and only if its points lie
in `W`.

## Main results

* `AlgebraicGeometry.Space.range_le_openSubspaceOfPoints_of_range_subset`: the case of any morphism
  of presheaves, in one direction.
* `AlgebraicGeometry.Space.range_le_openSubspaceOfPoints_iff`,
  `AlgebraicGeometry.Space.exists_factor_openSubspaceOfPoints_iff`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03BZ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The range of a morphism of presheaves whose points lie in `W` is contained in the subfunctor of
the sections whose points lie in `W`. -/
theorem range_le_openSubspaceOfPoints_of_range_subset {G X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (q : G ⟶ X) (W : Set (points B S hS X)) (h : Set.range (pointsMap B S hS G q) ⊆ W) :
    Subfunctor.range q ≤ openSubspaceOfPoints B S hS X W := by
  rintro T _ ⟨y, rfl⟩
  rw [mem_openSubspaceOfPoints_iff]
  change Set.range (pointsMap B S hS (yoneda.obj T.unop)
    (yonedaEquiv.symm (q.app (Opposite.op T.unop) y))) ⊆ W
  rw [← yonedaEquiv_symm_naturality_right, pointsMap_comp, Set.range_comp]
  rintro _ ⟨x, -, rfl⟩
  exact h ⟨x, rfl⟩

/-- The range of a morphism `t : A ⟶ F` from a scheme lies in the subfunctor of the sections of
`F` whose points lie in `W` if and only if the image of the points of `A` lies in `W`. -/
theorem range_le_openSubspaceOfPoints_iff {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : Set (points B S hS F)) {A : BigFppfOver B S hS} (t : yoneda.obj A ⟶ F) :
    Subfunctor.range t ≤ openSubspaceOfPoints B S hS F W ↔
      Set.range (pointsMap B S hS (yoneda.obj A) t) ⊆ W := by
  constructor
  · intro h
    have h1 : t.app (Opposite.op A) (𝟙 A) ∈
        (openSubspaceOfPoints B S hS F W).obj (Opposite.op A) := h _ ⟨𝟙 A, rfl⟩
    rw [mem_openSubspaceOfPoints_iff] at h1
    have ht : yonedaEquiv.symm (t.app (Opposite.op A) (𝟙 A)) = t := by
      rw [← yonedaEquiv_apply, Equiv.symm_apply_apply]
    rwa [ht] at h1
  · exact range_le_openSubspaceOfPoints_of_range_subset B S hS t W

/-- A morphism `t : A ⟶ F` from a scheme factors through the subfunctor of the sections of
`F` whose points lie in `W` if and only if the image of the points of `A` lies in `W`. -/
theorem exists_factor_openSubspaceOfPoints_iff {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : Set (points B S hS F)) {A : BigFppfOver B S hS} (t : yoneda.obj A ⟶ F) :
    (∃ k : yoneda.obj A ⟶ (openSubspaceOfPoints B S hS F W).toFunctor,
        k ≫ (openSubspaceOfPoints B S hS F W).ι = t) ↔
      Set.range (pointsMap B S hS (yoneda.obj A) t) ⊆ W := by
  rw [← range_le_openSubspaceOfPoints_iff B S hS W t]
  refine ⟨fun ⟨k, hk⟩ X x hx ↦ ?_, fun h ↦ ⟨Subfunctor.lift t h, Subfunctor.lift_ι t h⟩⟩
  obtain ⟨y, rfl⟩ := hx
  exact hk ▸ (k.app X y).property

end AlgebraicGeometry.Space

end
