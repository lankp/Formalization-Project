/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.Varieties.Geometrically.ConnectedGalois
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparableClosure

/-!
# A criterion for geometric connectedness

Let `T ⟶ X` be a morphism of schemes over a field. If `T` is geometrically connected and
`X` is connected, then `X` is geometrically connected.

## Main results

* `AlgebraicGeometry.geometricallyConnected_of_comp_of_connectedSpace`: the statement above.

## References

* [EGA IV, Corollaire 4.5.13.1(i)]
* [Stacks Project, Tag 056R](https://stacks.math.columbia.edu/tag/056R)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- If a connected scheme over a field admits a morphism over that field from a geometrically
connected scheme, then it is geometrically connected. -/
@[stacks 056R]
lemma geometricallyConnected_of_comp_of_connectedSpace
    (k : Type u) [Field k] {T X : Scheme.{u}} (f : T ⟶ X)
    (p : X ⟶ Spec (.of k)) [GeometricallyConnected (f ≫ p)] [ConnectedSpace X] :
    GeometricallyConnected p := by
  let K := SeparableClosure k
  apply (geometricallyConnected_iff_connectedSpace_baseChange k K p).2
  by_contra h
  exact not_connectedSpace_of_galois_baseChange k K f p
    (GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback (f ≫ p) _)) h ‹_›

end AlgebraicGeometry
