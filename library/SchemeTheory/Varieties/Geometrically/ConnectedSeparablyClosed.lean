/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedSeparablyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected
public import SchemeTheory.Varieties.Geometrically.ConnectedAffine
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Connected components after extending a separably closed field

Let `X` be a scheme over a separably closed field `k`. The projection to `X` of the base change of
`X` along a field extension is a bijection on connected components. Hence `X` is geometrically
connected if and only if it is connected.

## Main results

* `AlgebraicGeometry.baseChange_connectedComponents_bijective`: the bijection on connected
  components.
* `AlgebraicGeometry.geometricallyConnected_iff_connectedSpace`: geometric connectedness over a
  separably closed field is connectedness.

## References

* [Stacks Project, Tag 0363](https://stacks.math.columbia.edu/tag/0363)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The spectrum of a field extension of a separably closed field is geometrically connected. -/
private lemma geometricallyConnected_spec (k k' : Type u) [Field k] [IsSepClosed k]
    [Field k'] [Algebra k k'] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :=
  (geometricallyConnected_spec_iff k k').2
    ((Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum k k').2 inferInstance)

/-- Let `X` be a scheme over a separably closed field `k` and `k' / k` a field extension. The
projection `X ×ₖ Spec k' ⟶ X` induces a bijection on connected components. -/
@[stacks 0363 "bijection on connected components",
  ega "III 4.3.4" "special case",
  ega "IV 4.4.1" "special case",
  ega "IV 4.5.15" "special case",
  ega "IV 4.5.21" "more general",
  ega "IV 4.5.6" "(i), special case", sga "3 VIA 4.1" "special case"]
theorem baseChange_connectedComponents_bijective
    (k k' : Type u) [Field k] [IsSepClosed k] [Field k'] [Algebra k k']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    Function.Bijective
      (pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k k')))).continuous.connectedComponentsMap := by
  let g : Spec (.of k') ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  have : GeometricallyConnected g := geometricallyConnected_spec k k'
  simpa only [Function.Bijective, Function.Injective, Function.Surjective,
    Scheme.Hom.connectedComponentsHomeomorph_apply] using
    ((pullback.fst f g).connectedComponentsHomeomorph (pullback.fst f g).isOpenMap).bijective

/-- A scheme over a separably closed field is geometrically connected if and only if it is
connected. -/
@[stacks 0363 "geometric connectedness",
  ega "IV 4.4.4" "more general",
  ega "IV 8.4.5" "special case"]
theorem geometricallyConnected_iff_connectedSpace
    (k : Type u) [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔ ConnectedSpace X := by
  refine ⟨fun _ ↦ GeometricallyConnected.connectedSpace_of_subsingleton f, fun _ ↦ ?_⟩
  rw [AlgebraicGeometry.geometricallyConnected_iff,
    AlgebraicGeometry.geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : GeometricallyConnected g := geometricallyConnected_spec k K
  exact GeometricallyConnected.connectedSpace (pullback.fst f g) (pullback.fst f g).isOpenMap

end AlgebraicGeometry
