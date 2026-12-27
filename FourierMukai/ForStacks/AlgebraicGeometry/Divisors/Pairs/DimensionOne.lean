/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Existence
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension

/-!
# Klt pairs in dimension one

## Main results

* `AlgebraicGeometry.IsKltPair.lt_one`: the coefficients of `Δ` for a klt pair are smaller than one.
* `AlgebraicGeometry.isKltPair_iff_of_topologicalKrullDim_le_one`: in dimension one, this is the
  only condition.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.12.
-/

public section

open CategoryTheory Order
open Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNoetherian W] [IsNormal W] {Δ : AlgebraicCycle W ℚ}

/-- The coefficients of `Δ` for a klt pair $(W, \Delta)$ are smaller than one: the discrepancy of
`P` as a prime divisor of `W` is $-\operatorname{coeff}_P(\Delta)$. -/
theorem IsKltPair.lt_one (h : IsKltPair Δ) (w : W) : Δ w < 1 := by
  by_cases hw : coheight w = 1
  · obtain ⟨ω, hω, s, hΔ, h1⟩ := h.exists_neg_one_lt_discrepancy
    have h2 := h1 W (𝟙 W) (Stacks.Chow.isBirational_id W) w hw
    rw [discrepancy_of_mem_isoOpen _ _ _ _ _
      ((𝟙 W : W ⟶ W).mem_isoOpen_iff.2 ⟨⊤, trivial, inferInstance⟩)] at h2
    have h3 : Δ ((𝟙 W : W ⟶ W) w) = Δ w := rfl
    linarith
  · rw [show Δ w = 0 from not_not.1 fun h0 ↦ hw (h.isWeilDivisor h0)]
    exact one_pos

/-- **Remark 9.12** (`rem:vanishing-comparison`), last paragraph.

Source statement: "Finally, suppose that $\dim W = 1$. […] Hence, $(W,\Delta)$ is klt if, and only
if, all coefficients of $\Delta$ are $< 1$."

Here the dimension is at most one.  The other paragraphs of the remark compare the definitions with
those of Lyu–Murayama and Kollár and are not stated here, among them the claim that every prime
divisor on a normal scheme which is separated, birational and of finite type over `W` is the
birational transform of one, with the same discrepancy, on a normal scheme proper and birational
over `W`. -/
@[paper Lan26m "rem:vanishing-comparison" "(dimension one)"]
theorem isKltPair_iff_of_topologicalKrullDim_le_one (hW : topologicalKrullDim W ≤ 1)
    (hΔ : IsPair Δ) : IsKltPair Δ ↔ ∀ w, Δ w < 1 := by
  refine ⟨IsKltPair.lt_one, fun h1 ↦ ?_⟩
  obtain ⟨ω, hω, s, h2⟩ := hΔ.isRatCartier
  refine ⟨hΔ.isWeilDivisor, hΔ.nonneg, ω, hω, s, h2, fun Y _ _ h _ hh y _ ↦ ?_⟩
  rw [discrepancy_of_mem_isoOpen h hh hω s h2 (mem_isoOpen_of_coheight_le_one h hh
    (by exact_mod_cast (coheight_le_topologicalKrullDim (h y)).trans hW))]
  linarith [h1 (h y)]

end AlgebraicGeometry
