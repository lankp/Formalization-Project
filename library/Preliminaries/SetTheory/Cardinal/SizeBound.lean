/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/SetTheory/Cardinal/SizeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Preliminaries.Tags.StacksAttribute

/-!
# The Stacks size bound function (Stacks 046U)

Stacks 046U introduces the auxiliary cardinal function
`Bound(κ) = max {κ ^ ℵ₀, κ⁺}`, used in Chapter 3 to fix a cardinal large enough that a
class of schemes bounded by `κ` stays inside a fixed set: it is the size bound appearing in
the construction of the big site `Sch_α` (Stacks 000J), where one closes a collection of
schemes under the constructions of interest by repeatedly enlarging `κ` to `Bound(κ)`.

Both ingredients are needed: `κ ^ ℵ₀` absorbs countable sequences of data (affine charts,
countable unions), while the cardinal successor `κ⁺` guarantees strict growth even when
`κ ^ ℵ₀ = κ`. On `Cardinal`, `Order.succ` *is* the cardinal successor `κ⁺`, since the
cardinals are well-ordered, so `Order.succ κ` needs no further translation.

## Main results

Besides the definition, this file collects the cardinal arithmetic behind the cutoff
cardinals of Stacks 000J and 000U.

* `Cardinal.power_aleph0_lt_of_isStrongPrelimit` and
  `Cardinal.stacksBound_lt_of_isStrongPrelimit`: a strong limit cardinal above `ℵ₀` is
  closed under `lam ↦ lam ^ ℵ₀` and under `Bound`.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace Cardinal

/-- A power of two cardinals bounded by an infinite cardinal `μ` is bounded by `2 ^ μ`. -/
private theorem power_le_two_power_of_le {μ a b : Cardinal.{u}}
    (hμ : aleph0 ≤ μ) (ha : a ≤ μ) (hb : b ≤ μ) : a ^ b ≤ 2 ^ μ :=
  calc
    a ^ b ≤ (2 ^ μ) ^ μ :=
      (power_le_power_right (ha.trans (cantor μ).le)).trans
        (power_le_power_left (power_ne_zero _ two_ne_zero) hb)
    _ = 2 ^ μ := by rw [← power_mul, mul_eq_self hμ]

/-- A strong limit cardinal `κ > ℵ₀` is closed under `lam ↦ lam ^ ℵ₀`: writing
`mu = max lam ℵ₀`, we have `lam ^ ℵ₀ ≤ 2 ^ mu < κ`. -/
theorem power_aleph0_lt_of_isStrongPrelimit {κ lam : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (h : IsStrongPrelimit κ) (hlam : lam < κ) : lam ^ ℵ₀ < κ :=
  (power_le_two_power_of_le (le_max_right lam ℵ₀) (le_max_left _ _) (le_max_right _ _)).trans_lt
    (h (max_lt hlam hκ))

/-- A power of two cardinals below a strong prelimit uncountable cardinal stays below it. -/
theorem power_lt_of_isStrongPrelimit {κ a b : Cardinal.{u}} (hκ : aleph0 < κ)
    (hlim : κ.IsStrongPrelimit) (ha : a < κ) (hb : b < κ) : a ^ b < κ :=
  (power_le_two_power_of_le (le_max_left aleph0 (max a b))
    (le_max_left a b |>.trans (le_max_right _ _))
    (le_max_right a b |>.trans (le_max_right _ _))).trans_lt
    (hlim (max_lt hκ (max_lt ha hb)))

end Cardinal
