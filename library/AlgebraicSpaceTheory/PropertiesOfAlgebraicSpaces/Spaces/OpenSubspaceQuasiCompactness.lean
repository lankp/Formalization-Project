/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceQuasiCompactOperations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.RingTheory.Etale.Finite

/-!
# Quasi-compact open subspaces of an algebraic space

## Main results

* `AlgebraicGeometry.Space.isCompact_range_of_isQuasiCompactSpace`: the points of a quasi-compact
  open subspace form a compact set.
* `AlgebraicGeometry.Space.exists_openSubspace_range_eq_union`: the union of two open subspaces.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_preimage_of_isQuasiCompact`: the preimage of a
  quasi-compact open subspace along a quasi-compact morphism is quasi-compact.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The points of a quasi-compact open subspace form a compact subset. -/
theorem isCompact_range_of_isQuasiCompactSpace {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hGqc : IsQuasiCompactSpace B S hS G.toFunctor) :
    IsCompact (Set.range (pointsMap B S hS G.toFunctor G.ι)) := by
  have := compactSpace_points_of_isQuasiCompactSpace B S hS hG.1 hGqc
  exact isCompact_range (continuous_pointsMap B S hS G.ι)

/-- For open subspaces $G_1$ and $G_2$ of an algebraic space there is an open subspace which
contains them and has the points $|G_1| \cup |G_2|$. -/
theorem exists_openSubspace_range_eq_union {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {G₁ G₂ : Subfunctor X} (hG₁ : IsOpenSubspace B S hS G₁)
    (hG₂ : IsOpenSubspace B S hS G₂) :
    ∃ (G : Subfunctor X) (_hG : IsOpenSubspace B S hS G), G₁ ≤ G ∧ G₂ ≤ G ∧
      Set.range (pointsMap B S hS G.toFunctor G.ι) =
        Set.range (pointsMap B S hS G₁.toFunctor G₁.ι) ∪
          Set.range (pointsMap B S hS G₂.toFunctor G₂.ι) := by
  let e := openSubspacesOrderIso B S hS X hX
  let g : {G : Subfunctor X // IsOpenSubspace B S hS G} := e.symm (e ⟨G₁, hG₁⟩ ⊔ e ⟨G₂, hG₂⟩)
  have hge : e g = e ⟨G₁, hG₁⟩ ⊔ e ⟨G₂, hG₂⟩ := e.apply_symm_apply _
  refine ⟨g.1, g.2, ?_, ?_, ?_⟩
  · exact e.le_symm_apply (x := ⟨G₁, hG₁⟩) |>.2 le_sup_left
  · exact e.le_symm_apply (x := ⟨G₂, hG₂⟩) |>.2 le_sup_right
  · rw [← openSubspacesOrderIso_apply B S hS X hX g, hge]
    exact congrArg₂ (· ∪ ·) (openSubspacesOrderIso_apply B S hS X hX ⟨G₁, hG₁⟩)
      (openSubspacesOrderIso_apply B S hS X hX ⟨G₂, hG₂⟩)

/-- The preimage of a quasi-compact open subspace along a quasi-compact morphism is quasi-compact.
-/
theorem isQuasiCompactSpace_preimage_of_isQuasiCompact {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : Y ⟶ X)
    (hf : IsQuasiCompact B S hS f) {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hGqc : IsQuasiCompactSpace B S hS G.toFunctor) :
    IsQuasiCompactSpace B S hS (G.preimage f).toFunctor := by
  have hopen : IsOpen (Set.range (pointsMap B S hS G.toFunctor G.ι)) := by
    rw [← openSubspacesOrderIso_apply B S hS X hX ⟨G, hG⟩]
    exact (openSubspacesOrderIso B S hS X hX ⟨G, hG⟩).2
  refine isQuasiCompactSpace_of_isCompact_range B S hS hY
    (isOpenSubspace_preimage B S hS f G hX hY hG) ?_
  rw [range_pointsMap_preimage_ι]
  exact isQuasiCompactMap_pointsMap B S hS hY hX f hf hopen
    (isCompact_range_of_isQuasiCompactSpace B S hS hG hGqc)

end AlgebraicGeometry.Space
