/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Classical generators

An object `G` of a triangulated category is a classical generator of a subcategory if the
subcategory is the thick envelope of `G`, `CategoryTheory.ObjectProperty.triangEnvelope`.

## Main results

* `CategoryTheory.ObjectProperty.prop_of_triangEnvelope_singleton_eq`: a classical generator of a
  subcategory lies in it.

## Tags

triangulated category, thick subcategory, classical generator
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A classical generator of a subcategory lies in it. -/
theorem prop_of_triangEnvelope_singleton_eq {P : ObjectProperty C} {G : C}
    (h : (singleton G).triangEnvelope = P) : P G :=
  h.le _ (le_triangEnvelope _ _ (by simp))

end CategoryTheory.ObjectProperty
