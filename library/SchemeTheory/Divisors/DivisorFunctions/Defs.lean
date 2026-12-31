/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import SchemeTheory.PropertiesOfSchemes.Normal
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr

/-!
# The sections of the sheaf of a divisor in the function field

On an integral normal locally Noetherian scheme, the sections of $\mathcal{O}_X(D)$ over a nonempty
open subset `U` are the elements `f` of the function field with
$\operatorname{ord}_P(f) + \operatorname{coeff}_P(D) \geq 0$ for all prime divisors `P` meeting `U`.

## Main definitions

* `AlgebraicGeometry.divisorFunctions`: this submodule of the function field.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1) and
  Lemma 9.30.
-/

@[expose] public section

open Order

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]

instance Scheme.instNonemptyTopOpens (X : Scheme.{u}) [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨Classical.arbitrary X, trivial⟩⟩

/-- The sections of $\mathcal{O}_X(D)$ over a nonempty open subset `U` of an integral scheme, as a
submodule of the function field ([Lan26m, Definition 9.2 (1)]).  It is isomorphic to the module of
sections of `AlgebraicGeometry.divisorSheaf`, by
`AlgebraicGeometry.divisorSheafSectionsEquiv`. -/
noncomputable def divisorFunctions (D : AlgebraicCycle X ℤ) (U : X.Opens) [Nonempty U] :
    Submodule Γ(X, U) X.functionField where
  carrier := {f | f ≠ 0 → ∀ x ∈ U, coheight x = 1 → 0 ≤ X.ord f x + D x}
  zero_mem' h := absurd rfl h
  add_mem' {f g} hf hg h x hx h1 := by
    by_cases hf0 : f = 0
    · subst hf0
      rw [zero_add] at h ⊢
      exact hg h x hx h1
    by_cases hg0 : g = 0
    · subst hg0
      rw [add_zero] at h ⊢
      exact hf h x hx h1
    have := isDiscreteValuationRing_stalk_of_coheight_eq_one h1
    have h₁ := Scheme.ord_add (x := x) h
    have h₂ := hf hf0 x hx h1
    have h₃ := hg hg0 x hx h1
    rcases min_le_iff.1 h₁ with h | h <;> linarith
  smul_mem' a f hf h x hx h1 := by
    have ha : a ≠ 0 := by
      rintro rfl
      exact h (zero_smul _ _)
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact h (smul_zero _)
    linarith [hf hf0 x hx h1, Scheme.ord_le_smul hx ha f]

end AlgebraicGeometry
