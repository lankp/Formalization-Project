/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.CompactGenerationAdjunction
public import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory
public import StacksFrontier.Homology.Perfect.Characterizing

/-!
# Classical generators along a triangulated equivalence

A triangulated equivalence `e : C ≌ D` identifies the thick envelope `⟨G⟩` of an object `G` of `C`
with the thick envelope of `e(G)` (AxiomMath's `StacksDraft.Perfect.triangEnvelope_map_iff`).
Hence `G` classically generates the compact objects of `C` if and only if `e(G)` classically
generates those of `D`.

## Main results

* `CategoryTheory.Equivalence.triangEnvelope_singleton_functor_obj_eq_isCompactObject_iff`:
  classical generators of the compact objects correspond.

## References

* [Stacks Project, Tag 09SI](https://stacks.math.columbia.edu/tag/09SI)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)

## Tags

triangulated equivalence, classical generator, compact object
-/

public section

namespace CategoryTheory.Equivalence

open Limits Pretriangulated ObjectProperty

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [CategoryTheory.IsTriangulated D]
  (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated] [e.inverse.CommShift ℤ]
  [e.inverse.IsTriangulated]

/-- **Classical generators correspond under a triangulated equivalence**: the thick envelope of
`e(G)` is the subcategory of compact objects of `D` if and only if that of `G` is the subcategory of
compact objects of `C`.  Membership in the thick envelopes is compared by AxiomMath's
`StacksDraft.Perfect.triangEnvelope_map_iff`. -/
theorem triangEnvelope_singleton_functor_obj_eq_isCompactObject_iff (G : C) :
    (singleton (e.functor.obj G)).triangEnvelope = IsCompactObject.{w} (C := D) ↔
      (singleton G).triangEnvelope = IsCompactObject.{w} (C := C) := by
  constructor <;> intro h
  · ext K
    rw [← StacksDraft.Perfect.triangEnvelope_map_iff e, h, e.isCompactObject_functor_obj_iff]
  · ext K
    have : IsClosedUnderIsomorphisms (IsCompactObject.{w} (C := D)) :=
      isClosedUnderIsomorphisms_isCompactObject
    have i := e.counitIso.app K
    exact (prop_iff_of_iso _ i).symm.trans <|
      (StacksDraft.Perfect.triangEnvelope_map_iff e G _).trans <|
        (h ▸ (e.isCompactObject_functor_obj_iff _).symm).trans
          (prop_iff_of_iso (IsCompactObject.{w} (C := D)) i)

end CategoryTheory.Equivalence
