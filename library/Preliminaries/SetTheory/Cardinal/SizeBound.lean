/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/SetTheory/Cardinal/SizeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Powers below a strong limit cardinal

## Main results

* `Cardinal.power_aleph0_lt_of_isStrongPrelimit`: an uncountable strong limit cardinal is closed
  under `lam ↦ lam ^ ℵ₀`.
* `Cardinal.power_lt_of_isStrongPrelimit`: it is closed under powers.

## References

* [Stacks Project, Tag 046U](https://stacks.math.columbia.edu/tag/046U)
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace Cardinal

/-- If `a` and `b` are at most an infinite cardinal `μ`, then `a ^ b ≤ 2 ^ μ`. -/
private theorem power_le_two_power_of_le {μ a b : Cardinal.{u}}
    (hμ : aleph0 ≤ μ) (ha : a ≤ μ) (hb : b ≤ μ) : a ^ b ≤ 2 ^ μ :=
  calc
    a ^ b ≤ (2 ^ μ) ^ μ :=
      (power_le_power_right (ha.trans (cantor μ).le)).trans
        (power_le_power_left (power_ne_zero _ two_ne_zero) hb)
    _ = 2 ^ μ := by rw [← power_mul, mul_eq_self hμ]

/-- If `κ` is an uncountable strong limit cardinal and `a, b < κ`, then `a ^ b < κ`. -/
theorem power_lt_of_isStrongPrelimit {κ a b : Cardinal.{u}} (hκ : aleph0 < κ)
    (hlim : κ.IsStrongPrelimit) (ha : a < κ) (hb : b < κ) : a ^ b < κ :=
  (power_le_two_power_of_le (le_max_left aleph0 (max a b))
    (le_max_left a b |>.trans (le_max_right _ _))
    (le_max_right a b |>.trans (le_max_right _ _))).trans_lt
    (hlim (max_lt hκ (max_lt ha hb)))

/-- If `κ` is an uncountable strong limit cardinal and `lam < κ`, then `lam ^ ℵ₀ < κ`. -/
theorem power_aleph0_lt_of_isStrongPrelimit {κ lam : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (h : IsStrongPrelimit κ) (hlam : lam < κ) : lam ^ ℵ₀ < κ :=
  power_lt_of_isStrongPrelimit hκ h hlam hκ

end Cardinal
