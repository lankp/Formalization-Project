/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Basic

/-!
# The notions of pairs do not depend on the canonical divisor

## Main results

* `AlgebraicGeometry.isPair_iff`, `AlgebraicGeometry.isKltPair_iff`,
  `AlgebraicGeometry.isKltType_iff`, `AlgebraicGeometry.isCanonicalPair_iff`: the notions with any
  dualizing complex $\omega$ and any rational section `s`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.11.
-/

public section

open CategoryTheory Order
open DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNoetherian W] [IsNormal W] {ω : quasiCoherentDerivedCategory W}
  {Δ : AlgebraicCycle W ℚ}

/-- A klt pair is a pair. -/
theorem IsKltPair.isPair (h : IsKltPair Δ) : IsPair Δ := by
  obtain ⟨ω, hω, s, hΔ, -⟩ := h.exists_neg_one_lt_discrepancy
  exact ⟨h.isWeilDivisor, h.nonneg, ω, hω, s, hΔ⟩

/-- A canonical pair is a pair. -/
theorem IsCanonicalPair.isPair (h : IsCanonicalPair Δ) : IsPair Δ := by
  obtain ⟨ω, hω, s, hΔ, -⟩ := h.exists_nonneg_discrepancy
  exact ⟨h.isWeilDivisor, h.nonneg, ω, hω, s, hΔ⟩

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), for pairs.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$."

For the discrepancies (4) this is `AlgebraicGeometry.discrepancy_eq`. -/
@[paper Lan26m "rem:vanishing-pairs-choices" "(pairs)"]
theorem isPair_iff (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ IsRatCartier (logCanonicalDivisor hω s Δ) := by
  refine ⟨fun ⟨h₁, h₂, _, hω', s', h₃⟩ ↦
    ⟨h₁, h₂, isRatCartier_logCanonicalDivisor hω' hω s' s h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦
    ⟨h₁, h₂, ω, hω, s, h₃⟩⟩

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), for klt pairs.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$." -/
@[paper Lan26m "rem:vanishing-pairs-choices" "(klt pairs)"]
theorem isKltPair_iff (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsKltPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
      ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
        (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y := by
  refine ⟨fun ⟨h₁, h₂, _, hω', s', h₃, h₄⟩ ↦
    ⟨h₁, h₂, isRatCartier_logCanonicalDivisor hω' hω s' s h₃, fun Y _ _ h _ hh y hy ↦ ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, ω, hω, s, h₃, h₄⟩⟩
  exact discrepancy_eq h hh hω' hω s' s h₃ _ y ▸ h₄ Y h hh y hy

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), for schemes of klt type.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$."

To be excellent and over `ℚ` is part of the notion of klt type. -/
@[paper Lan26m "rem:vanishing-pairs-choices" "(klt type)"]
theorem isKltType_iff (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsKltType W ↔ IsExcellentOverRat W ∧ ∃ Δ : AlgebraicCycle W ℚ, Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
        ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
          (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y :=
  ⟨fun h ↦ ⟨h.toIsExcellentOverRat, h.exists_isKltPair.imp fun _ ↦ (isKltPair_iff hω s).1⟩,
    fun h ↦ ⟨h.1, h.2.imp fun _ ↦ (isKltPair_iff hω s).2⟩⟩

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), for canonical pairs.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$." -/
@[paper Lan26m "rem:vanishing-pairs-choices" "(canonical pairs)"]
theorem isCanonicalPair_iff (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsCanonicalPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ (∀ x, Δ x ≤ 1) ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
        ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
          (hh : IsBirational h) (y : Y), h.IsExceptionalPoint y →
            0 ≤ discrepancy h hh hω s hΔ y := by
  refine ⟨fun ⟨h₁, h₂, h₅, _, hω', s', h₃, h₄⟩ ↦
    ⟨h₁, h₂, h₅, isRatCartier_logCanonicalDivisor hω' hω s' s h₃, fun Y _ _ h _ hh y hy ↦ ?_⟩,
    fun ⟨h₁, h₂, h₅, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₅, ω, hω, s, h₃, h₄⟩⟩
  exact discrepancy_eq h hh hω' hω s' s h₃ _ y ▸ h₄ Y h hh y hy

end AlgebraicGeometry
