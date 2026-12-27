/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.GluedNormalization
public import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Zero detection by the shifts of an object (Section 2.1.2)

An object of a triangulated category receives only zero maps from the shifts of `G` if and only if
it is right orthogonal to the class of all objects isomorphic to a shift of `G`.

## Main results

* `FourierMukai.WeakApproximability.rightOrthogonal_shiftClosure_singleton_iff`: an
  object `E` is right orthogonal to the shift closure of `G` if and only if every morphism
  `G[n] ⟶ E` is zero.

## References

* [LP26, §2.1.2]
-/

public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- An object `E` is right orthogonal to the shift closure of `G` if and only if every morphism
`G[n] ⟶ E` is zero. -/
theorem rightOrthogonal_shiftClosure_singleton_iff (G E : C) :
    ((ObjectProperty.singleton G).shiftClosure ℤ).rightOrthogonal E ↔
      ∀ n : ℤ, ∀ f : G⟦n⟧ ⟶ E, f = 0 := by
  constructor
  · intro h n f
    exact h f ⟨G, n, Iso.refl _, by simp⟩
  · intro h X f hX
    obtain ⟨A, n, e, hA⟩ := hX
    obtain rfl : G = A := (ObjectProperty.singleton_iff _ _).1 hA
    rw [← cancel_epi e.inv, comp_zero]
    exact h n (e.inv ≫ f)

end FourierMukai.WeakApproximability
