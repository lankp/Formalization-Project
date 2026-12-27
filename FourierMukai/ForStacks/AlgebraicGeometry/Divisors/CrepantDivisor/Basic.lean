/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic

/-!
# Discrepancies over a crepant model

Let `h : Y ⟶ W` be a proper birational morphism of normal schemes and let `B` be the divisor with
$K_Y + B = h^*(K_W + \Delta)$.

## Main results

* `AlgebraicGeometry.logCanonicalDivisor_crepantDivisor`: $K_Y + B = h^*(K_W + \Delta)$.
* `AlgebraicGeometry.crepantDivisor_apply`: the coefficients of `B` are the negatives of the
  discrepancies.
* `AlgebraicGeometry.discrepancy_comp`: a prime divisor on a model of `Y` has the same discrepancy
  with respect to $(W, \Delta)$ and to $(Y, B)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (3).

## Tags

discrepancy, crepant, canonical divisor
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y Z : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  [IsNoetherian Z] [IsNormal Z] {ω : quasiCoherentDerivedCategory W} (h : Y ⟶ W) [IsProper h]
  (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
  {Δ : AlgebraicCycle W ℚ} (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))

/-- The coefficients of `B` are the numbers $-a(F, W, \Delta)$. -/
theorem crepantDivisor_apply (y : Y) :
    crepantDivisor h hh hω s hΔ y = -discrepancy h hh hω s hΔ y :=
  (neg_sub _ _).symm

/-- The divisor `B` is a `ℚ`-divisor: its coefficients are zero outside the points of codimension
one. -/
theorem isWeilDivisor_crepantDivisor : (crepantDivisor h hh hω s hΔ).IsWeilDivisor := by
  intro y hy
  by_contra h1
  have h2 : ratCartierPullback h hh.isMaximallyDominating hΔ y = 0 := not_not.1 fun h0 ↦
    h1 ((isRatCartier_ratCartierPullback h hh.isMaximallyDominating hΔ).isWeilDivisor h0)
  have h3 : canonicalDivisor h hh hω s y = 0 := not_not.1 fun h0 ↦
    h1 ((s.properShriek h hh hω).isWeilDivisor_divisor (isDualizingComplex_properShriek h ω hω) h0)
  refine hy ?_
  rw [crepantDivisor_apply, discrepancy, h2, h3, Int.cast_zero, sub_zero, neg_zero]

/-- $K_Y + B = h^*(K_W + \Delta)$. -/
theorem logCanonicalDivisor_crepantDivisor :
    logCanonicalDivisor (isDualizingComplex_properShriek h ω hω) (s.properShriek h hh hω)
      (crepantDivisor h hh hω s hΔ) = ratCartierPullback h hh.isMaximallyDominating hΔ :=
  add_sub_cancel _ _

/-- The divisor $K_Y + B$ is `ℚ`-Cartier. -/
theorem isRatCartier_logCanonicalDivisor_crepantDivisor :
    IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek h ω hω)
      (s.properShriek h hh hω) (crepantDivisor h hh hω s hΔ)) :=
  logCanonicalDivisor_crepantDivisor h hh hω s hΔ ▸
    isRatCartier_ratCartierPullback h hh.isMaximallyDominating hΔ

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), a step of the proof: the discrepancies with
respect to $(W, \Delta)$ and to $(Y, B)$ agree.

Source statement: "$K_{Y^{\prime\prime}} - (h \circ g)^\ast(K_W+\Delta) = K_{Y^{\prime\prime}} -
g^\ast(K_Y + B)$". -/
theorem discrepancy_comp (g : Z ⟶ Y) [IsProper g] (hg : IsBirational g) (z : Z) :
    discrepancy (g ≫ h) (hg.comp hh) hω s hΔ z =
      discrepancy g hg (isDualizingComplex_properShriek h ω hω) (s.properShriek h hh hω)
        (isRatCartier_logCanonicalDivisor_crepantDivisor h hh hω s hΔ) z := by
  have h1 : ratCartierPullback g hg.isMaximallyDominating
      (isRatCartier_logCanonicalDivisor_crepantDivisor h hh hω s hΔ) =
        ratCartierPullback g hg.isMaximallyDominating
          (isRatCartier_ratCartierPullback h hh.isMaximallyDominating hΔ) := by
    congr 1
    exact logCanonicalDivisor_crepantDivisor h hh hω s hΔ
  rw [discrepancy, discrepancy, canonicalDivisor_comp g h hg hh hω s, h1,
    ratCartierPullback_comp g h hg.isMaximallyDominating hh.isMaximallyDominating]

end AlgebraicGeometry
