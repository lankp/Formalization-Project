/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Fields.KummerExtension.Defs
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.GenericFunctions.Affine
public import SchemeTheory.Divisors.WeilDivisor.Defs
import Preliminaries.Fields.KummerExtension.Invariants
import SchemeTheory.Varieties.Geometrically.NormalTFAE

/-!
# Invariants of cyclic covers and divisors

Let `B` be a normal Noetherian domain with fraction field `K`, let $x \in B$ be nonzero and `C` the
integral closure of `B` in $L = K[t]/(t^w - x)$.

## Main results

* `AlgebraicGeometry.algebraMap_mem_cyclicModule_iff_isDivisorSection`: $t^a C \cap K$ consists of
  the global sections of $\mathcal{O}(-\lceil aD \rceil)$, where
  $D = \frac{1}{w}\operatorname{div}(x)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.36.

## Tags

cyclic cover, invariants, Weil divisor
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry

variable {B : CommRingCat.{u}} [IsDomain B] [IsNormal (Spec B)] [IsLocallyNoetherian (Spec B)]
  {K : Type u} [Field K] [Algebra B K] [IsFractionRing B K] {w : ℕ} {x : K}

/-- For integers `a`, `m`, `n` and `w ≠ 0`, `w n - a m` is not negative if and only if `n` is at
least the round-up of `(a / w) m`. This is the condition at one prime divisor in [Lan26m, Lemma
9.36]. -/
private theorem mul_sub_mul_nonneg_iff (hw : w ≠ 0) (a m n : ℤ) :
    0 ≤ w * n - a * m ↔ 0 ≤ n - ⌈(a : ℚ) * (1 / w * m)⌉ := by
  have h : (0 : ℚ) < w := by exact_mod_cast Nat.pos_of_ne_zero hw
  rw [sub_nonneg, sub_nonneg, Int.ceil_le, ← mul_le_mul_iff_right₀ h]
  have e : (w : ℚ) * (a * (1 / w * m)) = a * m := by field_simp
  rw [e]
  exact_mod_cast Iff.rfl

/-- **Lemma 9.36** (`lem:vanishing-invariants`), the sections of a divisor.

Source statement: "Set $D := \frac{1}{w}\operatorname{div}(x)$. Then, for every integer $a$, […]
$t^aC \cap K = \Gamma(\operatorname{Spec}(B),\mathcal{O}_{\operatorname{Spec}(B)}(-\lceil aD
\rceil))$."

A section of the sheaf of a divisor is a rational function with
`AlgebraicGeometry.IsDivisorSection`.  The statement holds for every nonzero `x` in the fraction
field `K`, and it needs neither a root of unity nor that `B` contains $\mathbb{Q}$. -/
@[paper Lan26m "lem:vanishing-invariants" "(sections of a divisor)"]
theorem algebraMap_mem_cyclicModule_iff_isDivisorSection (hw : w ≠ 0) (hx : x ≠ 0) (a : ℤ)
    (k : K) :
    algebraMap K (AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)) k ∈
        AdjoinRoot.cyclicModule B hw hx a ↔
      IsDivisorSection (-AlgebraicCycle.roundUp
        (((principalCycle (specGenericFunctionsEquiv B K x)).toRat.mapRange ((1 / w : ℚ) * ·)
          (mul_zero _)).mapRange ((a : ℚ) * ·) (mul_zero _))) ⊤
            (specGenericFunctionsEquiv B K k) := by
  have : IsIntegrallyClosed B := (isNormal_spec_iff.1 ‹IsNormal (Spec B)›).isIntegrallyClosed
  rw [AdjoinRoot.algebraMap_mem_cyclicModule_iff,
    exists_algebraMap_eq_iff_forall_orderAt_nonneg]
  by_cases hk : k = 0
  · subst hk
    rw [zero_pow hw, zero_mul, map_zero]
    exact ⟨fun _ y _ _ h ↦ absurd rfl h,
      fun _ y _ ↦ (Scheme.orderAt_eq_zero_of_apply_eq_zero rfl).ge⟩
  · refine forall_congr' fun y ↦ ?_
    have hne := specGenericFunctionsEquiv_apply_ne_zero (B := B) hk
    rw [map_mul, Scheme.orderAt_mul
      (specGenericFunctionsEquiv_apply_ne_zero (pow_ne_zero w hk) _)
      (specGenericFunctionsEquiv_apply_ne_zero (zpow_ne_zero (-a) hx) _), ← zpow_natCast,
      orderAt_specGenericFunctionsEquiv_zpow hk, orderAt_specGenericFunctionsEquiv_zpow hx]
    have h1 := mul_sub_mul_nonneg_iff hw a ((Spec B).orderAt (specGenericFunctionsEquiv B K x) y)
      ((Spec B).orderAt (specGenericFunctionsEquiv B K k) y)
    rw [neg_mul, ← sub_eq_add_neg]
    exact ⟨fun h _ hy _ ↦ h1.1 (h hy), fun h hy ↦ h1.2 (h trivial hy (hne _))⟩

end AlgebraicGeometry
