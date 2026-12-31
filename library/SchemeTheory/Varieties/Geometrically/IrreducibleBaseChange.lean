/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometrically.BaseChange

/-!
# Geometric irreducibility after a field extension

A scheme over a field is geometrically irreducible if and only if its base change along a field
extension is.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_iff_baseChange_fieldExtension`: the statement above.

## References

* [Stacks Project, Tag 054P](https://stacks.math.columbia.edu/tag/054P)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- A scheme over a field is geometrically irreducible if and only if its base change along a field
extension is. -/
@[stacks 054P]
theorem geometricallyIrreducible_iff_baseChange_fieldExtension
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] {X : Scheme.{u}}
    (f : X ⟶ Spec (of k)) :
    GeometricallyIrreducible f ↔
      GeometricallyIrreducible
        (pullback.snd f (Spec.map (ofHom (algebraMap k k')))) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  rw [GeometricallyIrreducible.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms] at h ⊢
  intro K _ _
  obtain ⟨M, _, _, _, _, _, _⟩ := exists_common_extension k k' K
  have := surjective_iteratedBaseChangeComparison f _ _ _ _ _
    (specMap_algebraMap_comp k k' M) (specMap_algebraMap_comp k K M)
  have := h M
  exact (iteratedBaseChangeComparison f _ _ _ _ _ (specMap_algebraMap_comp k k' M)
    (specMap_algebraMap_comp k K M)).surjective.irreducibleSpace (Scheme.Hom.continuous _)

end AlgebraicGeometry
