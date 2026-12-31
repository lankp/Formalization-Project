/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/KGroup/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.GroupTheory.FreeAbelianGroup
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The zeroth `K`-group of a pretriangulated category

## Main definitions

* `CategoryTheory.Pretriangulated.K0`: the zeroth `K`-group `K₀(C)` of a pretriangulated category
  `C`.

## References

* [Stacks Project, Tag 0FCN](https://stacks.math.columbia.edu/tag/0FCN)
-/

@[expose] public section

namespace CategoryTheory.Pretriangulated

open Limits

universe v u

/-- The zeroth `K`-group `K₀(C)` of a pretriangulated category `C`: the free abelian group on the
objects of `C` modulo the relations `[Y] - [X] - [Z] = 0` for the distinguished triangles
`X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. -/
@[stacks 0FCN "for a pretriangulated category",
  sga "6 I 6.3" "triangulated case", sga "6 IV 1.1" "the group k(C)"]
abbrev K0 (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] : Type u :=
  FreeAbelianGroup C ⧸
    AddSubgroup.closure
      {x | ∃ T ∈ distTriang C,
        x = FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁ - FreeAbelianGroup.of T.obj₃}

end CategoryTheory.Pretriangulated

end
