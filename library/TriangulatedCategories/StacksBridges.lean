/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.Generators
public import TriangulatedCategories.WeakApproximability.CompactAb
public import TriangulatedCategories.WeakApproximability.CompactThick
public import TriangulatedCategories.WeakApproximability.GeneratorBridge
public import TriangulatedCategories.WeakApproximability.GluedNormalization
import TriangulatedCategories.WeakApproximability.Characterizations

/-!
# Bridges between AxiomMath/Stacks' categorical notions and the repository's

The categorical Stacks results that GL26 and LP26 use (Stacks 09SR, 09SN) are theorems of
AxiomMath/Stacks, stated with AxiomMath's notions of compact object, weak generator and
classical generator of the compact objects.  The repository states the same results with
its own notions (LP26 §2.1.2, GL26 §2.1).  This file proves that the notions agree, so
that `library/TriangulatedCategories/Generation/ClassicalGenerators.lean` can state AxiomMath's
theorems
for the repository's notions.

## Main results

* `isCompactObject_iff_isCompactAb`: for **any coproduct universe `w`**,
  independent of the Hom universe `v`, AxiomMath's `CategoryTheory.IsCompactObject.{w} K`
  (Stacks 07LS: for every `Type w`-indexed family with a coproduct,
  `⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` is bijective) is the repository's
  `DCAG.WeakApproximability.IsCompactAb.{w} K`
  (`library/TriangulatedCategories/WeakApproximability/Defs.lean`).  At `w = u`, `v = u + 1` this is
  compactness in AxiomMath's `D(𝒪_X)`.
* `isWeakTriangulatedGenerator_singleton_iff`: AxiomMath's
  `(ObjectProperty.singleton G).IsWeakTriangulatedGenerator` (Stacks 09SJ(3)) is
  `DCAG.WeakApproximability.IsZeroDetecting G` (zero detection by the shifts of `G`).
* `rightOrthogonal_ofObj_isZero_iff_isWeakTriangulatedGenerator`: the hypothesis of
  AxiomMath's 09SN, for a family `E`, is `(ObjectProperty.ofObj E).IsWeakTriangulatedGenerator`.
* `isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq`: for a pretriangulated `C` and
  a compact `G`, the repository's `IsClassicalGeneratorOnCompacts G` (every compact object
  lies in the thick envelope of `G`) is AxiomMath's `(singleton G).triangEnvelope =
  IsCompactObject.{w}` (the form of "`⟨G⟩ = D_c`" in AxiomMath's 09SR).  The inequality
  `⟨G⟩ ≤ D_c` is automatic: the compact objects form a triangulated subcategory stable
  under retracts (`DCAG.WeakApproximability.isCompactAb_of_mem_triangEnvelope`, proved in
  this library without coproducts).

## References

* [GL26, §2.1]
* [LP26, §2.1.2]
* [Stacks, Tags 07LS, 09SJ, 09SN, 09SR]
-/

public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Limits DCAG.WeakApproximability

universe w v u

section Compact

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Stacks 07LS** (bridge, any coproduct universe `w`): AxiomMath's compactness
`IsCompactObject.{w} K` is the repository's `IsCompactAb.{w} K`; the two are the
same condition (bijectivity of `⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` for `Type w`-indexed families).
The coproduct universe `w` is independent of the Hom universe `v`. -/
theorem isCompactObject_iff_isCompactAb (K : C) :
    IsCompactObject.{w} K ↔ IsCompactAb.{w} K :=
  ⟨fun h ↦ ⟨h.bijective_toAddMonoid_rightComp_sigmaι⟩, fun h ↦ ⟨h.bijective⟩⟩

/-- **Stacks 07LS** (bridge, one direction): AxiomMath's compactness
`IsCompactObject.{w} K` implies the repository's `IsCompactAb K`. -/
theorem isCompactAb_of_isCompactObject {K : C} (hK : IsCompactObject.{w} K) :
    IsCompactAb.{w} K :=
  (isCompactObject_iff_isCompactAb K).1 hK

/-- **Stacks 07LS** (bridge, other direction): the repository's `IsCompactAb K` implies
AxiomMath's compactness `IsCompactObject.{w} K`. -/
theorem isCompactObject_of_isCompactAb {K : C} (hK : IsCompactAb.{w} K) :
    IsCompactObject.{w} K :=
  (isCompactObject_iff_isCompactAb K).2 hK

/-- The two compactness properties of objects coincide. -/
theorem isCompactObject_eq_isCompactAb :
    (IsCompactObject.{w, v, u} (C := C) : ObjectProperty C) = fun K ↦ IsCompactAb.{w} K := by
  funext K
  exact propext (isCompactObject_iff_isCompactAb K)

end Compact

section Generator

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- **Stacks 09SJ(3)** (bridge): AxiomMath's weak generator
`(ObjectProperty.singleton G).IsWeakTriangulatedGenerator` is GL26's generation condition
`IsZeroDetecting G` (LP26 §2.1.2, GL26 §2.1): an object receiving only zero maps from the shifts of
`G` is zero. -/
theorem isWeakTriangulatedGenerator_singleton_iff (G : C) :
    (ObjectProperty.singleton G).IsWeakTriangulatedGenerator ↔ IsZeroDetecting G := by
  rw [isZeroDetecting_iff]
  constructor
  · intro h E hE
    exact h E ((rightOrthogonal_shiftClosure_singleton_iff G E).2 hE)
  · intro h K hK
    exact h ((rightOrthogonal_shiftClosure_singleton_iff G K).1 hK)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The hypothesis of AxiomMath's 09SN for a family `E` is AxiomMath's weak generation
by `ObjectProperty.ofObj E` (definitional). -/
theorem rightOrthogonal_ofObj_isZero_iff_isWeakTriangulatedGenerator {ι : Type*}
    (E : ι → C) :
    (∀ Y : C, ((ObjectProperty.ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y) ↔
      (ObjectProperty.ofObj E).IsWeakTriangulatedGenerator :=
  Iff.rfl

/-- The triangulated envelope of a compact object consists of compact objects: the
`IsCompactAb` objects form a triangulated subcategory stable under retracts
(`DCAG.WeakApproximability.isCompactAb_of_mem_triangEnvelope`,
`library/TriangulatedCategories/WeakApproximability/CompactThick.lean`; no coproducts needed), and
the two compactness
notions agree. -/
theorem triangEnvelope_singleton_le_isCompactObject (G : C) (hG : IsCompactAb.{w} G) :
    (ObjectProperty.singleton G).triangEnvelope ≤ IsCompactObject.{w, v, u} (C := C) :=
  fun _ hX ↦ isCompactObject_of_isCompactAb (isCompactAb_of_mem_triangEnvelope hG hX)

/-- **Classical generation of the compact objects** (bridge): for a compact `G`, the
repository's `IsClassicalGeneratorOnCompacts G` (every `IsCompactAb` object lies in the
triangulated envelope of `G`) is AxiomMath's `(singleton G).triangEnvelope =
IsCompactObject.{w}` (the form of "`⟨G⟩ = D_c`" in AxiomMath's 09SR). -/
theorem isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq (G : C) (hG : IsCompactAb.{w} G) :
    IsClassicalGeneratorOnCompacts.{w} G ↔
      (ObjectProperty.singleton G).triangEnvelope = IsCompactObject.{w, v, u} (C := C) := by
  rw [isClassicalGeneratorOnCompacts_iff]
  constructor
  · intro h
    refine le_antisymm (triangEnvelope_singleton_le_isCompactObject G hG) fun X hX ↦ ?_
    exact h X (isCompactAb_of_isCompactObject hX)
  · intro h X hX
    rw [h]
    exact isCompactObject_of_isCompactAb hX

end Generator

end DCAG.CategoricalPreliminaries
