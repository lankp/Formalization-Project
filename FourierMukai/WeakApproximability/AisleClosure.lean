/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.Recollement
public import FourierMukai.WeakApproximability.Closure
public import FourierMukai.WeakApproximability.AisleVanishing
public import FourierMukai.WeakApproximability.GluedTExact
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.Tactic

/-!
# Aisle closure lemmas

General facts about a fixed degree `D^{≤n}` of a t-structure: closure under existing colimits of
any shape, and closure under extensions.

## Main results

* `FourierMukai.WeakApproximability.TStructure.le_isClosedUnderColimitsOfShape`: Every existent
  colimit of objects in an aisle again lies in that aisle.
* `FourierMukai.WeakApproximability.TStructure.le_isTriangulatedClosed₂`: A fixed degree of a
  t-structure is closed under extensions.
* `FourierMukai.WeakApproximability.coprod_le_tStructure_le`,
  `FourierMukai.WeakApproximability.coprod_shiftTail_le`: the closure under coproducts and
  extensions of a class of objects of `D^{≤n}`, in particular of the nonnegative shifts of one, is
  contained in `D^{≤n}`.
-/

public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w vD uD vU uU

section AisleClosure

variable {C : Type uD} [Category.{vD} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Every existent colimit of objects in an aisle again lies in that aisle.
This is the orthogonality argument behind coproduct closure of aisles. -/
theorem TStructure.le_isClosedUnderColimitsOfShape (t : TStructure C) (n : ℤ)
    (J : Type uU) [Category.{vU} J] : (t.le n).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    apply (t.le_iff_isLE X n).2
    rw [t.isLE_iff_orthogonal n (n + 1) rfl]
    intro Y f hY
    apply p.isColimit.hom_ext
    intro j
    simpa using (t.isLE_iff_orthogonal n (n + 1) rfl _).1
      ⟨p.prop_diag_obj j⟩ Y (p.ι.app j ≫ f) hY

/-- A fixed degree of a t-structure is closed under extensions. -/
theorem TStructure.le_isTriangulatedClosed₂ (t : TStructure C) (n : ℤ) :
    (t.le n).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ (t.isLE₂ T hT n ⟨h₁⟩ ⟨h₃⟩).le

/-- The closure under coproducts and extensions of a class of objects of `D^{≤n}` is contained in
`D^{≤n}`. -/
theorem coprod_le_tStructure_le (t : TStructure C) {n : ℤ} {Q : ObjectProperty C}
    (hQ : Q ≤ t.le n) : Coprod.{w} Q ≤ t.le n := by
  have (J : Type w) : (t.le n).IsClosedUnderColimitsOfShape (Discrete J) :=
    TStructure.le_isClosedUnderColimitsOfShape t n (Discrete J)
  have : (t.le n).IsTriangulatedClosed₂ := TStructure.le_isTriangulatedClosed₂ t n
  exact Coprod.le hQ

/-- If `H` lies in `D^{≤n}`, so does every object of the closure of its shifts `H[m]`, `m ≥ 0`,
under coproducts and extensions. -/
theorem coprod_shiftTail_le (t : TStructure C) (H : C) (n : ℤ) (hH : t.le n H) :
    Coprod.{w} (shiftTail H 0) ≤ t.le n := by
  refine coprod_le_tStructure_le t ?_
  rintro X ⟨m, hm, ⟨e⟩⟩
  exact (t.le n).prop_of_iso e.symm
    (t.le_monotone (by lia) _ (t.le_shift n m (n - m) (by lia) H hH))

end AisleClosure

end FourierMukai.WeakApproximability
