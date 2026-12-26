/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.CompactnessRefutation

/-!
# Compact objects: the zero object

A zero object of a preadditive category is compact.

## Main results

* `FourierMukai.Examples.isCompactAb_zero`: non-vacuity of `IsCompactAb`: a zero object is compact
  (in any preadditive category).
-/

universe v u

namespace FourierMukai.Examples

open FourierMukai.CategoricalPreliminaries
open CategoryTheory Limits

open ZeroObject FourierMukai.WeakApproximability in
/-- Non-vacuity of `IsCompactAb`: a zero object is compact (in any preadditive
category). -/
theorem isCompactAb_zero {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    IsCompactAb.{v} (0 : C) :=
  isCompactAb_of_isZero (isZero_zero C)

end FourierMukai.Examples
