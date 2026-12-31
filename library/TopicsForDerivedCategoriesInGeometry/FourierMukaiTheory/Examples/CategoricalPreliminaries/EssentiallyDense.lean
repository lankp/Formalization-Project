/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Generation.EssentiallyDense

/-!
# Essentially dense functors: the identity

The identity functor of a pretriangulated category is essentially dense.

## Main results

* `DCAG.Examples.isEssentiallyDense_id`: non-vacuity: the identity functor is essentially
  dense.
-/

public section

universe v u

namespace DCAG.Examples

open DCAG.CategoricalPreliminaries
open CategoryTheory Limits Pretriangulated

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Non-vacuity: the identity functor is essentially dense. -/
theorem isEssentiallyDense_id : IsEssentiallyDense (𝟭 D) := fun Y ↦
  ⟨Y, ObjectProperty.le_triangEnvelopeIter _ 0 _ ((ObjectProperty.singleton_iff _ _).2 rfl)⟩

end DCAG.Examples
