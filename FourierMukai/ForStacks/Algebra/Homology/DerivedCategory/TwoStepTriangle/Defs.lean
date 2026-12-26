/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The object `A[1]` of the derived category: definitions

For an object `A` of an abelian category, `A[1]` is `A` placed in degree `-1`.

## Main definitions

* `DerivedCategory.shiftSingleIso`: the isomorphism of `A[1]` with `A` placed in degree `-1`.
* `DerivedCategory.homologyShiftSingleIso`: the isomorphism `H⁻¹(A[1]) ≅ A`.
-/

@[expose] public section

open CategoryTheory

universe w v u

noncomputable section

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The isomorphism `A[1] ≅ A` onto the object `A` placed in degree `-1`. -/
def shiftSingleIso (A : C) :
    ((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧ ≅ (singleFunctor C (-1)).obj A :=
  ((singleFunctors C).shiftIso 1 (-1) 0 (by lia)).app A

/-- The isomorphism `H⁻¹(A[1]) ≅ A`. -/
def homologyShiftSingleIso (A : C) :
    (homologyFunctor C (-1)).obj (((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧) ≅ A :=
  (homologyFunctor C (-1)).mapIso (shiftSingleIso A) ≪≫
    (singleFunctorCompHomologyFunctorIso C (-1)).app A

end DerivedCategory
