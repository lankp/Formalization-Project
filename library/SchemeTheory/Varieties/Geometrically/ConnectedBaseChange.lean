/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometrically.BaseChange

/-!
# Geometric connectedness after a field extension

A scheme over a field is geometrically connected if and only if its base change along a field
extension is.

## Main results

* `AlgebraicGeometry.geometricallyConnected_iff_baseChange_fieldExtension`: the statement above.

## References

* [Stacks Project, Tag 054N](https://stacks.math.columbia.edu/tag/054N)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- A scheme over a field is geometrically connected if and only if its base change along a field
extension is. -/
@[stacks 054N]
theorem geometricallyConnected_iff_baseChange_fieldExtension
    {X : Scheme.{u}} (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔
      GeometricallyConnected
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ⟨?_⟩⟩
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  obtain ⟨M, _, _, _, _, _, _⟩ := exists_common_extension k k' K
  have := surjective_iteratedBaseChangeComparison f _ _ _ _ _
    (specMap_algebraMap_comp k k' M) (specMap_algebraMap_comp k K M)
  have := h.geometrically_connectedSpace _ _ _
    (.of_hasPullback _ (Spec.map (CommRingCat.ofHom (algebraMap k' M))))
  exact (iteratedBaseChangeComparison f _ _ _ _ _ (specMap_algebraMap_comp k k' M)
    (specMap_algebraMap_comp k K M)).surjective.connectedSpace (Scheme.Hom.continuous _)

end AlgebraicGeometry
