/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/ConnectedComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IrreducibleComponents
public import SchemeTheory.Varieties.Geometrically.ConnectedBaseChange
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparablyClosed
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Connected components of the fibres of a morphism of schemes

The number of connected components of a geometric fibre does not depend on the separably closed
extension of the residue field.  This number and the locus of geometrically connected fibres are
compatible with base change.

## Main definitions

* `AlgebraicGeometry.numGeometricConnectedComponents`: the number of connected components of the
  geometric fibres.

## Main results

* `AlgebraicGeometry.geometricallyConnected_fiber_locus_pullback`: the locus of geometrically
  connected fibres is compatible with base change.
* `AlgebraicGeometry.enatCard_connectedComponents_fiberBaseChange`: each separably closed extension
  gives the same number.
* `AlgebraicGeometry.numGeometricConnectedComponents_eq_of_isPullback`: the number is compatible
  with base change.

## References

* [Stacks Project, Tag 055E](055E)
* [Stacks Project, Tag 055F](055F)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The locus of the points with geometrically connected fibre is compatible with base change. -/
@[stacks 055E]
theorem geometricallyConnected_fiber_locus_pullback
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    {y' : Y' |
        GeometricallyConnected ((pullback.snd f g).fiberToSpecResidueField y')} =
      g ⁻¹' {y : Y | GeometricallyConnected (f.fiberToSpecResidueField y)} := by
  ext y'
  change GeometricallyConnected ((pullback.snd f g).fiberToSpecResidueField y') ↔
    GeometricallyConnected (f.fiberToSpecResidueField (g y'))
  have h := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) y'
  have he : GeometricallyConnected ((pullback.snd f g).fiberToSpecResidueField y') ↔
      GeometricallyConnected (pullback.snd (f.fiberToSpecResidueField (g y'))
        (Spec.map (g.residueFieldMap y'))) := by
    have : MorphismProperty.RespectsIso (@GeometricallyConnected : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← h.isoPullback_hom_snd]
    exact MorphismProperty.cancel_left_of_respectsIso
      (P := (@GeometricallyConnected : MorphismProperty Scheme.{u})) h.isoPullback.hom
      (pullback.snd (f.fiberToSpecResidueField (g y')) (Spec.map (g.residueFieldMap y')))
  let : Algebra (Y.residueField (g y')) (Y'.residueField y') := (g.residueFieldMap y').hom.toAlgebra
  exact he.trans (geometricallyConnected_iff_baseChange_fieldExtension (Y.residueField (g y'))
    (Y'.residueField y') (f.fiberToSpecResidueField (g y'))).symm

variable {X Y : Scheme.{u}}

add_to_stacks 055F "geometric fibre" geometricFiber

private lemma enatCard_connectedComponents_pullback
    {k L : Type u} [Field k] [IsSepClosed k] [Field L] [Algebra k L] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (.of k)) :
    ENat.card (ConnectedComponents
      ((pullback q (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme))) =
      ENat.card (ConnectedComponents Z) :=
  ENat.card_congr (Equiv.ofBijective _ (baseChange_connectedComponents_bijective k L q))

/-- Isomorphic schemes have the same number of connected components. -/
lemma enatCard_connectedComponents_iso
    {A B : Scheme.{u}} (e : A ≅ B) :
    ENat.card (ConnectedComponents A) = ENat.card (ConnectedComponents B) := by
  let e' := e.hom.homeomorph
  exact ENat.card_congr (e'.isQuotientMap.isCoinducing.connectedComponentsHomeomorph
    (fun y ↦ e'.isConnected_preimage.mpr isConnected_singleton)).toEquiv

/-- The number of connected components of the geometric fibre of `f` at each point.  See also [EGA
IV, 4.5.2]. -/
@[stacks 055F "the function", ega "III 4.3.4" "geom. # of components", ega "IV 15.5.3"]
def numGeometricConnectedComponents (f : X ⟶ Y) : Y → ℕ∞ := fun y ↦
  ENat.card (ConnectedComponents
    (geometricFiber f y (SeparableClosure (Y.residueField y))))

/-- The number of connected components of the geometric fibre over a separably closed extension `K`
of `κ(y)` does not depend on `K`.  See also [EGA IV, 15.5.3]. -/
@[stacks 055F "well-definedness"]
theorem enatCard_connectedComponents_fiberBaseChange (f : X ⟶ Y) (y : Y)
    (K : Type u) [Field K] [Algebra (Y.residueField y) K] [IsSepClosed K] :
    ENat.card (ConnectedComponents (geometricFiber f y K)) =
      numGeometricConnectedComponents f y := by
  obtain ⟨M, _, _, _, _, _, _⟩ :=
    exists_common_extension (Y.residueField y) (SeparableClosure (Y.residueField y)) K
  have h (L : Type u) [Field L] [Algebra (Y.residueField y) L] [IsSepClosed L]
      [Algebra L M] [IsScalarTower (Y.residueField y) L M] :
      ENat.card (ConnectedComponents (geometricFiber f y L)) =
        ENat.card (ConnectedComponents (geometricFiber f y M)) :=
    (enatCard_connectedComponents_pullback (L := M) (pullback.snd (f.fiberToSpecResidueField y)
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) L))))).symm.trans
        (enatCard_connectedComponents_iso (geometricFiberIso f y L M))
  exact (h K).trans (h (SeparableClosure (Y.residueField y))).symm

/-- The number of connected components of the geometric fibres is compatible with base change. -/
@[stacks 055F "base change"]
theorem numGeometricConnectedComponents_eq_of_isPullback
    {X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (i : X' ⟶ X) (g : Y' ⟶ Y)
    (h : IsPullback i f' f g) :
    numGeometricConnectedComponents f' = numGeometricConnectedComponents f ∘ g := by
  funext y'
  let K := SeparableClosure (Y'.residueField y')
  let : Algebra (Y.residueField (g y')) K :=
    ((algebraMap (Y'.residueField y') K).comp (g.residueFieldMap y').hom).toAlgebra
  exact (enatCard_connectedComponents_iso (geometricFiberIsoOfIsPullback h y' K rfl)).trans
    (enatCard_connectedComponents_fiberBaseChange f (g y') K)

end AlgebraicGeometry

end

end
