/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.DualizingOpenImmersion
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.FiniteType
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Existence
import FourierMukai.ForStacks.AlgebraicGeometry.Variety.BirationalCodimensionOne

/-!
# Klt and canonical pairs on models of finite type

The definitions of klt and canonical pairs use the prime divisors of the normal schemes which are
proper and birational over `W`.  They do not change if one takes the normal schemes which are
separated, birational and of finite type over `W`.

## Main results

* `AlgebraicGeometry.isKltPair_iff_of_locallyOfFiniteType`: for klt pairs.
* `AlgebraicGeometry.isCanonicalPair_iff_of_locallyOfFiniteType`: for canonical pairs.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.12.

## Tags

klt pair, canonical pair, discrepancy, compactification
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] {ω : quasiCoherentDerivedCategory W}
  {Δ : AlgebraicCycle W ℚ}

/-- A prime divisor on a normal model is exceptional if and only if its image has codimension at
least two. -/
theorem isExceptionalPoint_iff_two_le_coheight [IsReduced Y] {h : Y ⟶ W} [IsProper h]
    (hh : IsBirational h) {y : Y} (hy : coheight y = 1) :
    h.IsExceptionalPoint y ↔ 2 ≤ coheight (h y) := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ⟨hy, fun h2 ↦ ?_⟩⟩
  · by_contra h2
    exact h1.2 (mem_isoOpen_of_coheight_le_one h hh (ENat.lt_two_iff.1 (not_le.1 h2)))
  · have := isIso_stalkMap_of_isIso_restrict h h.isoOpen h2
    rw [Scheme.coheight_apply_of_isIso_stalkMap h y, hy] at h1
    exact absurd h1 (by decide)

/-- **Remark 9.12** (`rem:vanishing-comparison`), klt pairs on models of finite type.

Source statement: "Hence, for models of finite type over $W$, the two definitions agree."

The two definitions are the one with the normal schemes proper and birational over `W` and the one
with the normal schemes `Y` which are separated, birational and of finite type over `W`.  In the
second one, the canonical divisor $K_Y$ is defined by the restriction to `Y` of the rational section
of $h^!\omega$ for a compactification $h \circ j$ of $f \colon Y \to W$. -/
@[paper Lan26m "rem:vanishing-comparison" "(klt pairs on models of finite type)"]
theorem isKltPair_iff_of_locallyOfFiniteType (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsKltPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
      ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (f : Y ⟶ W) [IsSeparated f]
        [LocallyOfFiniteType f] (hf : IsBirational f), ∃ (Z : Scheme.{u}) (_ : IsNoetherian Z)
          (_ : IsNormal Z) (j : Y ⟶ Z) (h : Z ⟶ W) (_ : IsOpenImmersion j) (_ : IsDominant j)
          (_ : IsProper h) (hh : IsBirational h), j ≫ h = f ∧ ∀ y : Y, coheight y = 1 →
          -1 < ((s.properShriek h hh hω).pullback j).divisor
            (isDualizingComplex_pullbackQCoh_of_isOpenImmersion j
              (isDualizingComplex_properShriek h ω hω)) y -
                ratCartierPullback f hf.isMaximallyDominating hΔ y := by
  rw [isKltPair_iff hω s]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun hΔ ↦
    ⟨fun h1 Y _ _ f _ _ hf ↦ ?_, fun h1 Y _ _ f _ hf y hy ↦ ?_⟩
  · obtain ⟨Z, _, _, j, h, _, _, _, hh, e, h2⟩ :=
      exists_isNormal_isProper_discrepancy_eq hW f hf hω s hΔ
    exact ⟨Z, ‹_›, ‹_›, j, h, ‹_›, ‹_›, ‹_›, hh, e, fun y hy ↦
      (h2 y hy).2.2 ▸ h1 Z h hh (j y) (h2 y hy).1⟩
  · obtain ⟨Z, _, _, j, h, _, _, _, hh, e, h2⟩ := h1 Y f hf
    have h3 : discrepancy f hf hω s hΔ y = discrepancy h hh hω s hΔ (j y) :=
      discrepancy_eq_of_isOpenImmersion hW (𝟙 Y) j f h hf hh (by rw [e, Category.id_comp]) hω s hΔ
        hy
    rw [h3, discrepancy_apply_of_isOpenImmersion j h hh hω s hΔ e hf.isMaximallyDominating]
    exact h2 y hy

/-- **Remark 9.12** (`rem:vanishing-comparison`), canonical pairs on models of finite type.

Source statement: "Hence, for models of finite type over $W$, the two definitions agree."

As in `AlgebraicGeometry.isKltPair_iff_of_locallyOfFiniteType`.  A prime divisor on a model of
finite type is exceptional if its image in `W` has codimension at least two. -/
@[paper Lan26m "rem:vanishing-comparison" "(canonical pairs on models of finite type)"]
theorem isCanonicalPair_iff_of_locallyOfFiniteType (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsCanonicalPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ (∀ x, Δ x ≤ 1) ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
      ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (f : Y ⟶ W) [IsSeparated f]
        [LocallyOfFiniteType f] (hf : IsBirational f), ∃ (Z : Scheme.{u}) (_ : IsNoetherian Z)
          (_ : IsNormal Z) (j : Y ⟶ Z) (h : Z ⟶ W) (_ : IsOpenImmersion j) (_ : IsDominant j)
          (_ : IsProper h) (hh : IsBirational h), j ≫ h = f ∧ ∀ y : Y, coheight y = 1 →
          2 ≤ coheight (f y) →
          0 ≤ ((s.properShriek h hh hω).pullback j).divisor
            (isDualizingComplex_pullbackQCoh_of_isOpenImmersion j
              (isDualizingComplex_properShriek h ω hω)) y -
                ratCartierPullback f hf.isMaximallyDominating hΔ y := by
  rw [isCanonicalPair_iff hω s]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun hΔ ↦ ⟨fun h1 Y _ _ f _ _ hf ↦ ?_, fun h1 Y _ _ f _ hf y hy ↦ ?_⟩
  · obtain ⟨Z, _, _, j, h, _, _, _, hh, e, h2⟩ :=
      exists_isNormal_isProper_discrepancy_eq hW f hf hω s hΔ
    refine ⟨Z, ‹_›, ‹_›, j, h, ‹_›, ‹_›, ‹_›, hh, e, fun y hy hy2 ↦ ?_⟩
    rw [← (h2 y hy).2.2]
    refine h1 Z h hh (j y) ((isExceptionalPoint_iff_two_le_coheight hh (h2 y hy).1).2 ?_)
    rwa [← Scheme.Hom.comp_apply, e]
  · obtain ⟨Z, _, _, j, h, _, _, _, hh, e, h2⟩ := h1 Y f hf
    have h3 : discrepancy f hf hω s hΔ y = discrepancy h hh hω s hΔ (j y) :=
      discrepancy_eq_of_isOpenImmersion hW (𝟙 Y) j f h hf hh (by rw [e, Category.id_comp]) hω s hΔ
        hy.1
    rw [h3, discrepancy_apply_of_isOpenImmersion j h hh hω s hΔ e hf.isMaximallyDominating]
    exact h2 y hy.1 ((isExceptionalPoint_iff_two_le_coheight hf hy.1).1 hy)

end AlgebraicGeometry
