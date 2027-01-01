/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.Defs
import TriangulatedCategories.WeakApproximability.Compactness

/-!
# Compact objects: the zero object

A zero object of a preadditive category is compact.

## Main results

* `DCAG.Examples.isCompactAb_zero`: non-vacuity of `IsCompactAb`: a zero object is compact
  (in any preadditive category).
-/

public section

universe v u

namespace DCAG.Examples

open CategoryTheory Limits

open ZeroObject DCAG.WeakApproximability in
/-- Non-vacuity of `IsCompactAb`: a zero object is compact (in any preadditive
category). -/
theorem isCompactAb_zero {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    IsCompactAb.{v} (0 : C) :=
  isCompactAb_of_isZero (isZero_zero C)

end DCAG.Examples
