/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RationalMapDomainOfDefinition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# Intersections of open subspaces

The intersection of two open subspaces of an algebraic space is an open subspace.

## References

* [Stacks Project, Tag 03JJ](https://stacks.math.columbia.edu/tag/03JJ)
* [Stacks Project, Tag 084N](https://stacks.math.columbia.edu/tag/084N)
* [Stacks Project, Tag 0EMQ](https://stacks.math.columbia.edu/tag/0EMQ)
* [Stacks Project, Tag 0EMR](https://stacks.math.columbia.edu/tag/0EMR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The intersection of two open subspaces is an open subspace. -/
theorem isOpenSubspace_inf (hX : IsAlgebraicSpace B S hS X) (V W : Subfunctor X)
    (hV : IsOpenSubspace B S hS V) (hW : IsOpenSubspace B S hS W) :
    IsOpenSubspace B S hS (V ⊓ W) := by
  set P := openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor V.ι) ∩
        Set.range (pointsMap B S hS W.toFunctor W.ι)) with hPdef
  have hPopen : IsOpenSubspace B S hS P :=
    isOpenSubspace_openSubspaceOfPoints B S hS hX _
      ((isOpen_range_pointsMap_of_isOpenImmersion B S hS V.ι hV.2).inter
        (isOpen_range_pointsMap_of_isOpenImmersion B S hS W.ι hW.2))
  have hrange : Set.range (pointsMap B S hS P.toFunctor P.ι) =
      Set.range (pointsMap B S hS V.toFunctor V.ι) ∩
        Set.range (pointsMap B S hS W.toFunctor W.ι) := by
    rw [hPdef, range_pointsMap_ι_openSubspaceOfPoints]
  have hPV : P ≤ V := le_of_range_pointsMap_ι_subset B S hS hV (hrange ▸ Set.inter_subset_left)
  have hPW : P ≤ W := le_of_range_pointsMap_ι_subset B S hS hW (hrange ▸ Set.inter_subset_right)
  have hle : V ⊓ W ≤ P := by
    refine le_of_range_pointsMap_ι_subset B S hS hPopen ?_
    rw [hrange]
    rintro x ⟨p, rfl⟩
    refine ⟨⟨pointsMap B S hS _ (Subfunctor.homOfLe (inf_le_left : V ⊓ W ≤ V)) p, ?_⟩,
      ⟨pointsMap B S hS _ (Subfunctor.homOfLe (inf_le_right : V ⊓ W ≤ W)) p, ?_⟩⟩ <;>
    rw [← pointsMap_comp_apply, Subfunctor.homOfLe_ι]
  rwa [le_antisymm hle (le_inf hPV hPW)]

end AlgebraicGeometry.Space

end
