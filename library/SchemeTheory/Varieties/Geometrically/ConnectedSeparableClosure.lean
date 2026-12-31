/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedSeparableClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import SchemeTheory.Varieties.Geometrically.ConnectedFiniteSeparable
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric connectedness over a separable closure

A scheme over a field is geometrically connected if and only if its base change to a separable
closure of the field is connected.

## Main results

* `AlgebraicGeometry.geometricallyConnected_iff_connectedSpace_baseChange`: the statement above.

## References

* [Stacks Project, Tag 0387](https://stacks.math.columbia.edu/tag/0387)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- Let `f : X ⟶ Z` be a morphism and `L ⟶ K ⟶ Z` spectra of fields. If the base change of `X` to
`L` is connected, then so is its base change to `K`. -/
@[ega "III 4.3.4" "more general"]
private lemma connectedSpace_pullback_of_comp {X Z : Scheme.{u}} (f : X ⟶ Z)
    {K L : Type u} [Field K] [Field L] (g : Spec (.of K) ⟶ Z) (y : Spec (.of L) ⟶ Spec (.of K))
    (h : ConnectedSpace (pullback f (y ≫ g) : Scheme.{u})) :
    ConnectedSpace (pullback f g : Scheme.{u}) :=
  have : Surjective y := inferInstance
  let p := (iteratedBaseChangeIso f g y _ rfl).inv ≫ pullback.fst (pullback.snd f g) y
  p.surjective.connectedSpace p.continuous

/-- A scheme over a field is geometrically connected if and only if its base change to a separable
closure is connected. -/
@[stacks 0387]
theorem geometricallyConnected_iff_connectedSpace_baseChange
    (k : Type u) [Field k] (ksep : Type u) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔
      ConnectedSpace (pullback f (Spec.map (ofHom (algebraMap k ksep))) : Scheme.{u}) := by
  refine ⟨fun hf ↦ hf.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _), fun hsep ↦ ?_⟩
  have : IsSepClosed ksep := IsSepClosure.sep_closed (k := k) (K := ksep)
  rw [geometricallyConnected_iff_forall_finite_separable f]
  intro k' _ _ _ _
  let ι : k' →ₐ[k] ksep := IsSepClosed.lift
  let : Algebra k' ksep := ι.toRingHom.toAlgebra
  have : IsScalarTower k k' ksep := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  apply connectedSpace_pullback_of_comp f _ (Spec.map (ofHom (algebraMap k' ksep)))
  rwa [specMap_algebraMap_comp k k' ksep]

end AlgebraicGeometry
