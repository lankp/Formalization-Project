/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.SingleHomology

/-!
# The object of a complex concentrated in one degree

## Main results

* `DerivedCategory.nonempty_iso_of_singleFunctor_shift_iso`: if $A[-p][a] \cong B[-q][b]$ and `B` is
  not zero, then $A \cong B$.

## Tags

derived category, cohomology
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- An object `A` in degree `p`, shifted by `a`, and a nonzero object `B` in degree `q`, shifted by
`b`, are isomorphic in the derived category only if `A` and `B` are isomorphic. -/
theorem nonempty_iso_of_singleFunctor_shift_iso {A B : C} {p q a b : ℤ}
    (e : ((singleFunctor C p).obj A)⟦a⟧ ≅ ((singleFunctor C q).obj B)⟦b⟧) (hB : ¬IsZero B) :
    Nonempty (A ≅ B) := by
  let e' : (singleFunctor C (p - a)).obj A ≅ (singleFunctor C (q - b)).obj B :=
    (((singleFunctors C).shiftIso a (p - a) p (by ring)).app A).symm ≪≫ e ≪≫
      ((singleFunctors C).shiftIso b (q - b) q (by ring)).app B
  obtain h | h := eq_or_ne (p - a) (q - b)
  · rw [h] at e'
    exact ⟨(singleFunctor C (q - b)).preimageIso e'⟩
  · exact absurd (((isZero_homology_singleFunctor_obj_of_ne A h).of_iso
      ((homologyFunctor C (q - b)).mapIso e'.symm)).of_iso
        ((singleFunctorCompHomologyFunctorIso C (q - b)).app B).symm) hB

end DerivedCategory
