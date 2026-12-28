/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SpecToStalk
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StacksFrontier.RingTheory.Excellent.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.RegularParameters
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Units
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular

/-!
# Discrepancies over a regular local ring

Let `R` be an excellent regular local ring with regular system of parameters $x_1, \dots, x_n$.  The
discrepancy of a prime divisor over the closed point, with valuation `v`, is at least
$\sum_i v(x_i) - 1$.

## Main results

* `AlgebraicGeometry.exists_divisor_eq_zero_of_isRegularLocalRing`: a dualizing complex of a regular
  local ring has a rational section with divisor $0$.
* `AlgebraicGeometry.sum_sub_one_le_discrepancy_of_isRegularLocalRing`.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.

## Tags

discrepancy, regular local ring, regular system of parameters
-/

public section

open CategoryTheory IsLocalRing Order IsDiscreteValuationRing Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsNormal (Spec (CommRingCat.of R))]
  {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))}

/-- A dualizing complex of a regular local ring has a rational section with divisor $0$, since every
Weil divisor on the spectrum is principal. -/
theorem exists_divisor_eq_zero_of_isRegularLocalRing (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) : ∃ s₁ : RationalSection ω.obj, s₁.divisor hω = 0 := by
  have hreg : IsRegular (Spec (CommRingCat.of R)) :=
    (isRegular_spec_iff R).2 (((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).1 ‹_›)
  obtain ⟨U, ψ, hU, hψ⟩ := (s.isWeilDivisor_divisor hω).isLocallyPrincipal_of_isRegular hreg
    (closedPoint R)
  have hU' (z : Spec (CommRingCat.of R)) : z ∈ U :=
    ((specializes_closedPoint (R := R) z).mem_open U.isOpen hU)
  obtain ⟨F, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hψ.ne_zero
  refine ⟨s.smul _ (Scheme.isUnit_iff_forall_ne_zero.1 (F⁻¹).isUnit), ?_⟩
  ext z
  have h₁ := hψ.mul_apply_eq z (hU' z)
  have h₂ : s.divisor hω z = Scheme.orderAt (F : (Spec (CommRingCat.of R)).GenericFunctions) z := by
    simpa using h₁
  rw [RationalSection.divisor_smul, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    principalCycle_apply, Scheme.orderAt_units_inv, h₂]
  simp

/-- **The inequality behind [Kol13, 2.10], for discrepancies.**  Let `R` be an excellent regular
local ring with regular system of parameters $x_1, \dots, x_n$, $h \colon Y \to \operatorname{Spec}
R$ proper and birational, `Y` normal Noetherian, and `y` a point of codimension one over the closed
point, with valuation `v`.  Then $\sum_i v(x_i) - 1 \leq a(y, \operatorname{Spec} R, 0)$. -/
theorem sum_sub_one_le_discrepancy_of_isRegularLocalRing (hR : IsExcellent R) {Y : Scheme.{u}}
    [IsNoetherian Y] [IsNormal Y] {n : ℕ} (hd : ringKrullDim R = n) {x : Fin n → R}
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (h : Y ⟶ Spec (CommRingCat.of R)) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s 0)) {y : Y} (hy : coheight y = 1)
    (hy' : h y = closedPoint R)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] {m : Fin n → ℕ}
    (hm : ∀ i, addVal _ (h.specToStalk y (x i)) = m i) :
    ∑ i, (m i : ℚ) - 1 ≤ discrepancy h hh hω s hΔ y := by
  obtain ⟨s₁, hs₁⟩ := exists_divisor_eq_zero_of_isRegularLocalRing hω s
  have hD : logCanonicalDivisor hω s₁ 0 = 0 := by
    ext z
    simp [logCanonicalDivisor_apply, hs₁]
  have hΔ₁ := isRatCartier_logCanonicalDivisor hω hω s s₁ hΔ
  have h₁ : IsLocalEquation (logCanonicalDivisor hω s₁ 0) 1 ⊤ 1 :=
    ⟨Scheme.isUnit_iff_forall_ne_zero.1 isUnit_one, fun z _ ↦ by
      rw [hD, Scheme.orderAt_one]
      simp⟩
  have h₂ := (isLocalEquation_ratCartierPullback h hh.isMaximallyDominating hΔ₁ h₁).mul_apply_eq y
    trivial
  rw [map_one, Scheme.orderAt_one, Nat.cast_one, one_mul, Int.cast_zero] at h₂
  rw [discrepancy_eq h hh hω hω s s₁ hΔ hΔ₁, discrepancy, h₂, sub_zero]
  exact_mod_cast sum_sub_one_le_canonicalDivisor_of_isRegularLocalRing hR hd hx h hh hω s₁ hs₁ hy
    hy' hm

end AlgebraicGeometry
