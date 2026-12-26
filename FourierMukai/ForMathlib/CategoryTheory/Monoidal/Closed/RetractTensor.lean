/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Retract

/-!
# Internal Homs as retracts of tensor products

## Main definitions

* `CategoryTheory.MonoidalClosed.retractTensorIhom`: `𝓗om(x, y)` is a retract of
  `𝓗om(x, x) ⊗ 𝓗om(x, y)`.

## Tags

closed monoidal category, internal hom, retract
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalClosed

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- In a closed monoidal category, `𝓗om(x, y)` is a retract of `𝓗om(x, x) ⊗ 𝓗om(x, y)`, by the unit
and the action of the ring object `𝓗om(x, x)`. -/
@[simps]
def retractTensorIhom (x y : C) [Closed x] :
    Retract ((ihom x).obj y) ((ihom x).obj x ⊗ (ihom x).obj y) where
  i := (λ_ _).inv ≫ MonoidalClosed.id x ▷ _
  r := comp x x y

end CategoryTheory.MonoidalClosed
