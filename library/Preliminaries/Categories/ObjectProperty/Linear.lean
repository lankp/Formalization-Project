/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear functors into full subcategories

A linear functor with values in a full subcategory is linear as a functor to that subcategory.

## Main results

* `CategoryTheory.ObjectProperty.instLinearLift`: `P.lift F hF` is `R`-linear if `F` is.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- The functor to a full subcategory induced by an `R`-linear functor is `R`-linear. -/
instance instLinearLift (P : ObjectProperty D) (F : C ⥤ D) (hF : ∀ X, P (F.obj X)) (R : Type*)
    [Semiring R] [Linear R C] [Linear R D] [F.Linear R] : (P.lift F hF).Linear R where
  map_smul f r := P.hom_ext (F.map_smul r f)

end CategoryTheory.ObjectProperty
