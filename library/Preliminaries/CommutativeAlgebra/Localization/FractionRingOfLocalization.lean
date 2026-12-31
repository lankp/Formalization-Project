/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.FieldSimp

/-!
# Fraction fields and localizations

## Main results

* `IsFractionRing.of_isLocalization_of_isFractionRing`: the fraction field of a localization of a
  domain is the fraction field of the domain.

## Tags

fraction field, localization
-/

public section

/-- If `A` is contained in the fraction field `K` of a localization `B` of `A`, then `K` is the
fraction field of `A`. -/
theorem IsFractionRing.of_isLocalization_of_isFractionRing {A B K : Type*} [CommRing A] [CommRing B]
    [Field K] [Algebra A B] [Algebra B K] [Algebra A K] [IsScalarTower A B K] (T : Submonoid A)
    [IsLocalization T B] [IsFractionRing B K] [FaithfulSMul A K] : IsFractionRing A K :=
  have := (algebraMap B K).domain_nontrivial
  .of_field _ _ fun z ↦ by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective B z
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj T x
    obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj T y
    have hs := (IsLocalization.map_units B s).map (algebraMap B K) |>.ne_zero
    have ht := (IsLocalization.map_units B t).map (algebraMap B K) |>.ne_zero
    have ha := congr(algebraMap B K $ha)
    have hc := congr(algebraMap B K $hc)
    have hy0 : algebraMap B K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    refine ⟨a * t, c * s, ?_⟩
    simp only [map_mul, IsScalarTower.algebraMap_apply A B K] at ha hc ⊢
    rw [← ha, ← hc]
    field_simp
