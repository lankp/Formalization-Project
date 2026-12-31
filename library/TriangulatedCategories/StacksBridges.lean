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
# Equivalent forms of compactness and of compact generation

Compact objects, objects whose shifts detect zero, and classical generators of the compact objects
have two definitions each, `IsCompactObject` and `IsCompactAb`, `IsWeakTriangulatedGenerator` and
`IsZeroDetecting`, `(singleton G).triangEnvelope = IsCompactObject` and
`IsClassicalGeneratorOnCompacts`.  This file proves that they agree.  So two theorems on a compact
generator `G`, proved for the first definitions, hold for the second
(`library/TriangulatedCategories/Generation/ClassicalGenerators.lean`): every compact object lies in
the thick closure of `G` ([Stacks, Tag 09SR]), and every object is a homotopy colimit of cells built
from direct sums of shifts of `G` ([Stacks, Tag 09SN]).

## Main results

* `isCompactObject_iff_isCompactAb`: for **any coproduct universe `w`**,
  independent of the Hom universe `v`, `CategoryTheory.IsCompactObject.{w} K`
  (for every `Type w`-indexed family with a coproduct,
  `⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` is bijective) is `DCAG.WeakApproximability.IsCompactAb.{w} K`
  (the `Ab`-valued `Hom(K, -)` preserves `Type w`-indexed coproducts;
  `library/TriangulatedCategories/WeakApproximability/Defs.lean`).  At `w = u`, `v = u + 1` this is
  compactness in `D(𝒪_X)` for an algebraic space `X`.
* `isWeakTriangulatedGenerator_singleton_iff`:
  `(ObjectProperty.singleton G).IsWeakTriangulatedGenerator` is
  `DCAG.WeakApproximability.IsZeroDetecting G` (zero detection by the shifts of `G`).
* `rightOrthogonal_ofObj_isZero_iff_isWeakTriangulatedGenerator`: that every object right orthogonal
  to the shifts of a family `E` is zero, the hypothesis of
  `exists_isHomotopyColimit_of_compactlyGenerated`, is
  `(ObjectProperty.ofObj E).IsWeakTriangulatedGenerator`.
* `isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq`: for a pretriangulated `C` and
  a compact `G`, `IsClassicalGeneratorOnCompacts G` (every compact object
  lies in the thick envelope of `G`) is `(singleton G).triangEnvelope =
  IsCompactObject.{w}`, that is, `⟨G⟩ = D_c`.  The inequality
  `⟨G⟩ ≤ D_c` is automatic: the compact objects form a triangulated subcategory stable
  under retracts (`DCAG.WeakApproximability.isCompactAb_of_mem_triangEnvelope`, without an
  assumption on coproducts).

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

/-- **The two forms of compactness agree** ([Stacks, Tag 07LS]), for any coproduct universe `w`:
`⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` is bijective for all `Type w`-indexed families (`IsCompactObject.{w}`)
if and only if the `Ab`-valued `Hom(K, -)` preserves `Type w`-indexed coproducts
(`IsCompactAb.{w}`). The coproduct universe `w` is independent of the Hom universe `v`. -/
theorem isCompactObject_iff_isCompactAb (K : C) :
    IsCompactObject.{w} K ↔ IsCompactAb.{w} K :=
  ⟨fun h ↦ ⟨h.bijective_toAddMonoid_rightComp_sigmaι⟩, fun h ↦ ⟨h.bijective⟩⟩

/-- If `⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` is bijective for all `Type w`-indexed families, then `K` is
compact in the sense of `IsCompactAb`. -/
theorem isCompactAb_of_isCompactObject {K : C} (hK : IsCompactObject.{w} K) :
    IsCompactAb.{w} K :=
  (isCompactObject_iff_isCompactAb K).1 hK

/-- If `K` is compact in the sense of `IsCompactAb`, then `⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)` is bijective
for all `Type w`-indexed families. -/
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
/-- **The two forms of zero detection agree** (compare [Stacks, Tag 09SJ]):
`(ObjectProperty.singleton G).IsWeakTriangulatedGenerator` and `IsZeroDetecting G` both say that an
object receiving only zero maps from the shifts of `G` is zero. -/
theorem isWeakTriangulatedGenerator_singleton_iff (G : C) :
    (ObjectProperty.singleton G).IsWeakTriangulatedGenerator ↔ IsZeroDetecting G := by
  rw [isZeroDetecting_iff]
  constructor
  · intro h E hE
    exact h E ((rightOrthogonal_shiftClosure_singleton_iff G E).2 hE)
  · intro h K hK
    exact h ((rightOrthogonal_shiftClosure_singleton_iff G K).1 hK)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Every object right orthogonal to the shifts of a family `E` is zero if and only if
`ObjectProperty.ofObj E` is a weak generator (by definition). -/
theorem rightOrthogonal_ofObj_isZero_iff_isWeakTriangulatedGenerator {ι : Type*}
    (E : ι → C) :
    (∀ Y : C, ((ObjectProperty.ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y) ↔
      (ObjectProperty.ofObj E).IsWeakTriangulatedGenerator :=
  Iff.rfl

/-- The triangulated envelope of a compact object consists of compact objects: the
`IsCompactAb` objects form a triangulated subcategory stable under retracts
(`DCAG.WeakApproximability.isCompactAb_of_mem_triangEnvelope`,
`library/TriangulatedCategories/WeakApproximability/CompactThick.lean`; no coproducts needed), and
the two forms of compactness agree. -/
theorem triangEnvelope_singleton_le_isCompactObject (G : C) (hG : IsCompactAb.{w} G) :
    (ObjectProperty.singleton G).triangEnvelope ≤ IsCompactObject.{w, v, u} (C := C) :=
  fun _ hX ↦ isCompactObject_of_isCompactAb (isCompactAb_of_mem_triangEnvelope hG hX)

/-- **The two forms of classical generation of the compact objects agree**: for a compact `G`, every
compact object lies in the triangulated envelope of `G` (`IsClassicalGeneratorOnCompacts G`) if and
only if this envelope is the class of compact objects, `⟨G⟩ = D_c`. -/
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
