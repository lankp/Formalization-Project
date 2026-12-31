/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/ExampleGenerator/GenBiproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.DerivedCategories.IteratedCone
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories

/-!
# Finite direct sums of objects of `⟨E⟩`

Let `⟨E⟩` be the smallest strictly full triangulated subcategory, closed under direct summands, that
contains the object `E` of a triangulated category.

## Main results

* `DCAG.TriangulatedGenerators.biproduct_summand_mem_gen`: the summands of a finite direct sum `E`
  lie in `⟨E⟩`.
* `DCAG.TriangulatedGenerators.constBiproduct_mem_gen`: a finite direct sum of copies of an object
  of `⟨E⟩` lies in `⟨E⟩`.

## References

* [Stacks Project, Tag 09SI](https://stacks.math.columbia.edu/tag/09SI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.TriangulatedGenerators

universe v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ k : ℤ, (shiftFunctor D k).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasFiniteBiproducts D]

omit [IsTriangulated D] in
/-- The summands of a finite direct sum `E` lie in `⟨E⟩`. -/
theorem biproduct_summand_mem_gen {J : Type} [Finite J] (f : J → D) (i : J) :
    f i ∈ gen (⨁ f) :=
  (genProp_iff _ _).1 (ObjectProperty.IsStableUnderRetracts.of_biproduct (genProp (⨁ f)) f
    ((genProp_iff _ _).2
      (mem_gen_of_iso ((shiftFunctorZero D ℤ).app (⨁ f)) (shift_mem_gen (⨁ f) 0))) i)

/-- A finite direct sum of copies of an object of `⟨E⟩` lies in `⟨E⟩`. -/
theorem constBiproduct_mem_gen {E Y : D} (hY : Y ∈ gen E) (J : Type) [Finite J] :
    (⨁ fun _ : J ↦ Y) ∈ gen E :=
  (genProp_iff _ _).1 ((genProp E).prop_of_isLimit_fan (biproduct.isLimit fun _ : J ↦ Y)
    fun _ ↦ (genProp_iff _ _).2 hY)

end DCAG.TriangulatedGenerators

end
