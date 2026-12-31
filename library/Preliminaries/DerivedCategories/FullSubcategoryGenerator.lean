/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/FullSubcategoryGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.DerivedCategories.Generators

/-!
# Generators of a triangulated subcategory

Let `P` be a triangulated subcategory of `C` and `Q` a property of objects of `P`. If every object
`K` of `P` such that all maps `E ⟶ K⟦j⟧` from the objects `E` of `Q` are zero is itself zero, then
`Q` generates `P`.

## References

* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `Q` be a property of objects of the triangulated subcategory `P` of `C`. If every object `K`
of `P` such that all maps `E ⟶ K⟦j⟧` from the objects `E` of `Q` are zero is itself zero, then `Q`
is a weak generator of `P`. -/
theorem isWeakTriangulatedGenerator_of_forall_hom_eq_zero (P : ObjectProperty C)
    [P.IsTriangulated] (Q : ObjectProperty P.FullSubcategory)
    (h : ∀ K : C, P K → (∀ E, Q E → ∀ (j : ℤ) (g : E.obj ⟶ K⟦j⟧), g = 0) → IsZero K) :
    Q.IsWeakTriangulatedGenerator := by
  rw [isWeakTriangulatedGenerator_iff]
  intro K hK
  by_contra hc
  push Not at hc
  refine hK (IsZero.of_full_of_faithful_of_isZero P.ι K
    (h K.obj K.property fun E hE j g ↦ ?_))
  let e := (P.ι.commShiftIso j).app K
  have h1 : g ≫ e.inv = 0 := by
    rw [← P.fullyFaithfulι.map_preimage (X := E) (Y := K⟦j⟧) (g ≫ e.inv),
      hc E hE j (P.fullyFaithfulι.preimage (g ≫ e.inv)), Functor.map_zero]
  exact ((Iso.comp_inv_eq e).1 h1).trans zero_comp

end CategoryTheory.ObjectProperty
