/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.GluedAisle
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic

/-!
# Extensionality of `t`-structures

A `t`-structure is determined by its degree-zero aisle: the shifted aisles come
from the shift axiom and the co-aisles are the right orthogonals of the
preceding aisles.

## Main results

* `FourierMukai.WeakApproximability.TStructure.ext_le_zero`: Extensionality of `t`-structures: Two
  `t`-structures with the same degree-zero aisle are equal.
-/

public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The degree-zero aisle determines every shifted aisle.  This is the
shift-invariance step in the extensionality principle for `t`-structures. -/
theorem TStructure.le_eq_of_le_zero {t₁ t₂ : TStructure C}
    (h : t₁.le 0 = t₂.le 0) : t₁.le = t₂.le := by
  funext n
  ext X
  rw [le_iff_shift_zero t₁ n X, le_iff_shift_zero t₂ n X, h]

/-- The co-aisle in degree `n` is the right orthogonal of the aisle in degree
`n - 1`.  This is the object-property form of
`TStructure.isGE_iff_orthogonal`. -/
theorem TStructure.ge_iff_rightOrthogonal_le_pred (t : TStructure C)
    (n : ℤ) (X : C) :
    t.ge n X ↔ (t.le (n - 1)).rightOrthogonal X := by
  rw [t.ge_iff_isGE, t.isGE_iff_orthogonal (n - 1) n (by lia)]
  simp only [ObjectProperty.rightOrthogonal_iff, t.le_iff_isLE]

/-- Equal aisle functions determine equal co-aisle functions, by the
orthogonality characterization of the co-aisles of a `t`-structure. -/
theorem TStructure.ge_eq_of_le {t₁ t₂ : TStructure C}
    (h : t₁.le = t₂.le) : t₁.ge = t₂.ge := by
  funext n
  ext X
  rw [TStructure.ge_iff_rightOrthogonal_le_pred,
    TStructure.ge_iff_rightOrthogonal_le_pred, h]

/-- The degree-zero aisle determines every shifted co-aisle. -/
theorem TStructure.ge_eq_of_le_zero {t₁ t₂ : TStructure C}
    (h : t₁.le 0 = t₂.le 0) : t₁.ge = t₂.ge :=
  TStructure.ge_eq_of_le (TStructure.le_eq_of_le_zero h)

/-- **Extensionality of `t`-structures.**  Two `t`-structures with the same
degree-zero aisle are equal.  No separate hypothesis on co-aisles is needed:
orthogonality and the truncation axioms determine them. -/
theorem TStructure.ext_le_zero {t₁ t₂ : TStructure C}
    (h : t₁.le 0 = t₂.le 0) : t₁ = t₂ := by
  have hle := TStructure.le_eq_of_le_zero h
  have hge := TStructure.ge_eq_of_le_zero h
  cases t₁
  cases t₂
  simp_all

end FourierMukai.WeakApproximability
