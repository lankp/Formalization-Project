/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/GradedObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.GradedObject
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.FiniteProducts
import Preliminaries.Tags.StacksAttribute

/-!
# Graded objects

## Main results

* `CategoryTheory.GradedObject.hasMap_of_finite`: a graded object with finitely many nonzero terms
  over every index `j` has the coproducts over the fibres of `p : I → J`.

## References

* [Stacks Project, Tag 0125](https://stacks.math.columbia.edu/tag/0125)
* [Stacks Project, Tag 09MG](https://stacks.math.columbia.edu/tag/09MG)
-/

@[expose] public section

add_to_stacks 0125 "for an arbitrary index type and an arbitrary category"
  CategoryTheory.GradedObject
add_to_stacks 0125 "the category structure" CategoryTheory.GradedObject.categoryOfGradedObjects

add_to_stacks 09MG "for the shift by `s` in an additive group; the tag is `s = 1`"
  CategoryTheory.GradedObject.hasShift
add_to_stacks 09MG "the terms of the shift"
  CategoryTheory.GradedObject.shiftFunctor_obj_apply
add_to_stacks 09MG "the shift on morphisms" CategoryTheory.GradedObject.shiftFunctor_map_apply

namespace CategoryTheory.GradedObject

variable {C : Type*} [Category* C]

/-- In a category with finite coproducts, a graded object `X` with finitely many nonzero terms
over every `j` has the coproducts over the fibres of `p : I → J`. -/
theorem hasMap_of_finite {I J : Type*} [Limits.HasFiniteCoproducts C] (X : GradedObject I C)
    (p : I → J) (h : ∀ j, {i | p i = j ∧ ¬ Limits.IsZero (X i)}.Finite) : X.HasMap p := fun j ↦
  Limits.hasCoproduct_of_finite_not_isZero _
    (((h j).preimage Subtype.val_injective.injOn).subset fun i hi ↦ ⟨i.2, hi⟩)

end CategoryTheory.GradedObject
