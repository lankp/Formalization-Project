/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/LocallySmallClassicalGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.ShrinkHomsTriangulated

/-!
# Compact generators of locally small triangulated categories

Let `T` be a triangulated category that is locally small in `w` and has coproducts indexed by
`Type w`.

## Main results

* `CategoryTheory.ObjectProperty.triangEnvelope_singleton_le_isCompactObject`: the triangulated
  envelope of a compact object consists of compact objects.
* `CategoryTheory.Pretriangulated.triangEnvelope_eq_isCompactObject_of_locallySmall`: the
  triangulated envelope of a compact weak generator consists of all compact objects.
* `triangEnvelope_singleton_eq_of_isCompactObject_iff_of_locallySmall` in the same namespace:
  the same for a property that is equivalent to being compact.

## References

* [Stacks Project, Tag 09QH](https://stacks.math.columbia.edu/tag/09QH)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.ObjectProperty

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]

omit [IsTriangulated T] in
/-- The triangulated envelope of a compact object consists of compact objects. -/
theorem triangEnvelope_singleton_le_isCompactObject [HasCoproducts.{w} T] (E : T)
    [IsCompactObject.{w} E] :
    (ObjectProperty.singleton E).triangEnvelope ≤ IsCompactObject.{w, _, _} (C := T) := by
  obtain ⟨hiso, htri, -, -⟩ :
      ObjectProperty.IsClosedUnderIsomorphisms (IsCompactObject.{w, _, _} (C := T)) ∧ _ :=
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject
      (D := T)
  have : ObjectProperty.IsStableUnderRetracts (IsCompactObject.{w, _, _} (C := T)) :=
    ⟨fun r hB ↦ isCompactObject_of_retract hB r.i r.r r.retract⟩
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  exact ‹IsCompactObject.{w} E›

/-- A compact weak generator classically generates the compact objects ([Stacks, Tag 09SR],
(2) ⇒ (1)), for a triangulated category `T` which is `LocallySmall.{w}` and has direct sums
indexed by `Type w`. If the compact object `E` is a weak generator of `T`, then the triangulated
envelope of `E` is exactly the property of being a compact object. -/
theorem _root_.CategoryTheory.Pretriangulated.triangEnvelope_eq_isCompactObject_of_locallySmall
    [LocallySmall.{w} T] [HasCoproducts.{w} T] (E : T) (hEc : IsCompactObject.{w} E)
    (hE : (ObjectProperty.singleton E).IsWeakTriangulatedGenerator) :
    (ObjectProperty.singleton E).triangEnvelope = IsCompactObject.{w, _, _} (C := T) := by
  refine le_antisymm (triangEnvelope_singleton_le_isCompactObject E) (fun X hX ↦ ?_)
  obtain ⟨D, _, _, _, _, _, _, e, _, _, _, _, _, _, hD⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} T
  have := hD inferInstance
  have : HasCoproducts.{w} D := fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have : IsCompactObject.{w} (e.functor.obj E) :=
    (isCompactObject_iff_isCompactObject_obj e.functor E).1 hEc
  have henv :=
    ((isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated
      (e.functor.obj E)).1 (isWeakTriangulatedGenerator_obj_of_equivalence e E hE)).1
  have hFX : (ObjectProperty.singleton (e.functor.obj E)).triangEnvelope (e.functor.obj X) := by
    rw [henv]
    exact (isCompactObject_iff_isCompactObject_obj e.functor X).1 hX
  let Q := (ObjectProperty.singleton E).triangEnvelope.inverseImage e.inverse
  have : Q.IsStableUnderRetracts := isStableUnderRetracts_inverseImage _ e.inverse
  have hle : (ObjectProperty.singleton (e.functor.obj E)).triangEnvelope ≤ Q := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact ObjectProperty.prop_of_iso (ObjectProperty.singleton E).triangEnvelope (e.unitIso.app E)
      (ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff E E).2 rfl))
  exact ObjectProperty.prop_of_iso (ObjectProperty.singleton E).triangEnvelope
    (e.unitIso.app X).symm (hle _ hFX)

/-- Let `T` be a triangulated category that is locally small in `w` and has coproducts indexed by
`Type w`, and let `P` be a property that holds exactly for the compact objects. The triangulated
envelope of a compact weak generator of `T` is `P`. -/
theorem triangEnvelope_singleton_eq_of_isCompactObject_iff_of_locallySmall [LocallySmall.{w} T]
    [HasCoproducts.{w} T] (E : T) [IsCompactObject.{w} E]
    (hE : (ObjectProperty.singleton E).IsWeakTriangulatedGenerator) (P : ObjectProperty T)
    (hP : ∀ X : T, IsCompactObject.{w} X ↔ P X) :
    (ObjectProperty.singleton E).triangEnvelope = P := by
  rw [triangEnvelope_eq_isCompactObject_of_locallySmall E inferInstance hE]
  ext X
  exact hP X

end CategoryTheory.ObjectProperty

end
