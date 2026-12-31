/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/GeometricallyConnectedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.Varieties.Geometrically.ConnectedFiniteSeparable

/-!
# Geometrically connected fibres and étale neighbourhoods

## Main results

* `AlgebraicGeometry.geometricallyConnected_fiber_iff_forall_etaleNeighborhood`: a fibre is
  geometrically connected if and only if its pullback to each étale neighbourhood is connected.

## References

* [Stacks Project, Tag 03GZ](03GZ)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- In a cartesian square, the fibre at `y` of the base change is connected if and only if the fibre
at `g y`, base changed to `κ(y)`, is. -/
private lemma connectedSpace_fiber_iff_baseChange {P X S U : Scheme.{u}}
    {a : P ⟶ X} {b : P ⟶ U} {f : X ⟶ S} {g : U ⟶ S}
    (h : IsPullback a b f g) (y : U) : ConnectedSpace (b.fiber y) ↔
    ConnectedSpace (pullback (f.fiberToSpecResidueField (g y))
      (Spec.map (g.residueFieldMap y)) : Scheme.{u}) :=
  ((isPullback_fiberToSpecResidueField_of_isPullback h y).flip.isoIsPullback
    _ _ (IsPullback.of_hasPullback _ _).flip).hom.homeomorph.connectedSpace_iff

/-- If the base change of `X` to an extension `k'` of `k` is connected, so is that to an isomorphic
extension. -/
private lemma connectedSpace_pullback_of_algEquiv {k k' K : Type u}
    [Field k] [Field k'] [Field K] [Algebra k k'] [Algebra k K]
    (e : k' ≃ₐ[k] K) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (h : ConnectedSpace (pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme.{u})) :
    ConnectedSpace (pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) := by
  let i : Spec (.of k') ⟶ Spec (.of K) := Spec.map e.symm.toRingEquiv.toCommRingCatIso.hom
  have hi : Spec.map (CommRingCat.ofHom (algebraMap k k')) =
      i ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    dsimp [i]
    rw [← Spec.map_comp]
    congr 1
    ext x
    change (algebraMap k k') x = e.symm ((algebraMap k K) x)
    exact (e.symm.commutes x).symm
  have : IsIso i := by
    dsimp [i]
    infer_instance
  exact (asIso (pullback.map _ _ _ _ (𝟙 _) i (𝟙 _) (by simp)
    (by simpa using hi))).hom.homeomorph.connectedSpace_iff.mp h

/-- The fibre of `f` at `s` is geometrically connected if and only if, for each étale neighbourhood
`(U, u)` of `(S, s)`, the fibre at `u` of the base change to `U` is connected. -/
@[stacks 03GZ]
theorem geometricallyConnected_fiber_iff_forall_etaleNeighborhood
    {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    GeometricallyConnected (f.fiberToSpecResidueField s) ↔
      ∀ U : EtaleNeighborhood S s,
        ConnectedSpace ((pullback.snd f U.toBase).fiber U.point) := by
  refine ⟨fun hf U ↦ (connectedSpace_fiber_iff_baseChange
    (IsPullback.of_hasPullback f U.toBase) U.point).2 <|
      (U.map_point.symm ▸ hf).geometrically_connectedSpace _ _ _ (.of_hasPullback _ _),
    fun h ↦ ?_⟩
  rw [geometricallyConnected_iff_forall_finite_separable]
  intro k _ _ _ _
  obtain ⟨U, ⟨e⟩⟩ := exists_etaleNeighborhood_residueField_algEquiv S s k
  have hU := (connectedSpace_fiber_iff_baseChange
    (IsPullback.of_hasPullback f U.toBase) U.point).1 (h U)
  let : Algebra (S.residueField s) (U.scheme.residueField U.point) :=
    U.residueFieldMap.hom.toAlgebra
  refine connectedSpace_pullback_of_algEquiv e (f.fiberToSpecResidueField s) ?_
  cases U with
  | mk T y g heq =>
    cases heq
    have hm : Spec.map (g.residueFieldMap y) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (S.residueField (g y)) (T.residueField y))) := rfl
    exact (pullback.congrHom rfl hm).hom.homeomorph.connectedSpace_iff.mp hU

end AlgebraicGeometry
