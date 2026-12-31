/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.GenericFlatness
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Varieties.Geometrically.ReducedBaseChange

/-!
# Geometrically reduced fibres

## Main results

* `AlgebraicGeometry.geometricallyReduced_fiber_set_eq_preimage_of_isPullback`: the locus of the
  points with geometrically reduced fibre commutes with base change.
* `AlgebraicGeometry.isReduced_fiber_of_geometricallyReduced_fiberToSpecResidueField`: a
  geometrically reduced fibre is reduced.

## References

* [Stacks Project, Tag 0576](https://stacks.math.columbia.edu/tag/0576)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The set of points with geometrically reduced fibre commutes with base change. -/
@[stacks 0576]
theorem geometricallyReduced_fiber_set_eq_preimage_of_isPullback
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (i : X' ⟶ X) (g : Y' ⟶ Y)
    (h : IsPullback i f' f g) :
    {y' : Y' | GeometricallyReduced (f'.fiberToSpecResidueField y')} =
      g ⁻¹' {y : Y | GeometricallyReduced (f.fiberToSpecResidueField y)} := by
  ext y'
  change GeometricallyReduced (f'.fiberToSpecResidueField y') ↔
    GeometricallyReduced (f.fiberToSpecResidueField (g y'))
  let : Algebra (Y.residueField (g y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  let hp := isPullback_fiberToSpecResidueField_of_isPullback h y'
  have he : IsPullback hp.isoPullback.inv
      (pullback.snd (f.fiberToSpecResidueField (g y')) (Spec.map (g.residueFieldMap y')))
      (f'.fiberToSpecResidueField y') (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hp.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
  exact ⟨fun hf ↦ (geometricallyReduced_iff_baseChange_fieldExtension
    (Y.residueField (g y')) (Y'.residueField y')
    (f.fiberToSpecResidueField (g y'))).mpr (MorphismProperty.of_isPullback he hf),
    fun hf ↦ MorphismProperty.of_isPullback hp hf⟩

/-- A geometrically reduced fibre is reduced. -/
theorem isReduced_fiber_of_geometricallyReduced_fiberToSpecResidueField
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (h : GeometricallyReduced (f.fiberToSpecResidueField y)) :
    IsReduced (f.fiber y) :=
  h.geometrically_isReduced (𝟙 _) (𝟙 _) (f.fiberToSpecResidueField y) IsPullback.of_id_fst

end AlgebraicGeometry
