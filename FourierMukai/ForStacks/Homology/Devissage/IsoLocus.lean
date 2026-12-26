/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import StacksFrontier.Homology.Devissage.IsoLocusOfNatTrans

/-!
# The locus of invertibility of a natural transformation of exact functors is thick

For a natural transformation `τ` between exact functors, not assumed to commute with the shift, the
objects at every shift of which `τ` is invertible (AxiomMath's
`StacksDraft.CompactDevissage.isoLocus`) form a thick subcategory.

## Main results

* `StacksDraft.CompactDevissage.isoLocus τ` is triangulated and stable under retracts (instances).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace StacksDraft.CompactDevissage

variable {D D' : Type*} [Category* D] [Category* D'] [HasShift D ℤ] {F G : D ⥤ D'} (τ : F ⟶ G)

/-- The objects at every shift of which `τ` is invertible are closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsoLocus : (isoLocus τ).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ isoLocus_of_iso τ e h⟩

/-- The objects at every shift of which `τ` is invertible are stable under shifts. -/
instance instIsStableUnderShiftIsoLocus : (isoLocus τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun _ h ↦ isoLocus_shift τ h m⟩

/-- The objects at every shift of which `τ` is invertible are stable under retracts. -/
instance instIsStableUnderRetractsIsoLocus : (isoLocus τ).IsStableUnderRetracts where
  of_retract r h n := MorphismProperty.of_retract (P := .isomorphisms D')
    (τ.retractArrowApp (r.map (shiftFunctor D n))) (h n)

variable [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

/-- The natural transformation `τ` is invertible at every shift of a zero object. -/
instance instContainsZeroIsoLocus : (isoLocus τ).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := D)
    have h (n : ℤ) := (shiftFunctor D n).map_isZero hZ
    exact ⟨Z, hZ, fun n ↦ Limits.IsZero.isIso (F.map_isZero (h n)) (G.map_isZero (h n)) _⟩

/-- The objects at every shift of which `τ` is invertible form a triangulated subcategory. -/
instance instIsTriangulatedIsoLocus : (isoLocus τ).IsTriangulated where
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    isoLocus_obj₃ τ _ (inv_rot_of_distTriang T hT) ((isoLocus τ).le_shift (-1) _ h₃) h₁

end StacksDraft.CompactDevissage
