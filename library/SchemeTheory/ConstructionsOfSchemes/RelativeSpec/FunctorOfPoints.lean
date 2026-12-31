/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpec/FunctorOfPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# Cancelling an isomorphism in a factorization

If `a ≫ h = b` with `h` an isomorphism, then `b ≫ inv h = a`.

## Main results

* `DCAG.RelativeSpecFunctorOfPoints.comp_inv_eq_of_comp_eq`: Cancel an isomorphism on the right of a
  known factorization.
-/

@[expose] public section

open CategoryTheory

namespace DCAG.RelativeSpecFunctorOfPoints

variable {C : Type*} [Category C]

/-- Cancel an isomorphism on the right of a known factorization. -/
theorem comp_inv_eq_of_comp_eq {X Y Z : C} {a : X ⟶ Y} {h : Y ⟶ Z} [IsIso h] {b : X ⟶ Z}
    (w : a ≫ h = b) : b ≫ inv h = a :=
  (IsIso.comp_inv_eq h).mpr w.symm

end DCAG.RelativeSpecFunctorOfPoints
