/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
public import Preliminaries.CommutativeAlgebra.Flat.GenericFlatness
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.Tags.StacksAttribute

/-!
# Reduced fibres

Reducedness and geometric reducedness of the fibres of a finite type morphism of schemes.
Both properties spread from the fibre over a generic point of an irreducible target to all
fibres over a nonempty open subset, and the geometrically reduced locus is compatible with
arbitrary base change.

## Main results

* `AlgebraicGeometry.geometricallyReduced_fiber_set_eq_preimage_of_isPullback`: the locus of
  geometrically reduced fibres commutes with arbitrary base change.
* `AlgebraicGeometry.isReduced_fiber_of_geometricallyReduced_fiberToSpecResidueField`: a
  geometrically reduced fibre is reduced.

## Implementation notes

A finite type morphism is expressed by Mathlib's two predicates `LocallyOfFiniteType` and
`QuasiCompact`. Irreducibility of the target is expressed by `IrreducibleSpace`, and a chosen
generic point by `IsGenericPoint η Set.univ`. A base change is represented by an arbitrary
pullback square, and fibres by `Scheme.Hom.fiberToSpecResidueField`, so geometric reducedness
is taken over the appropriate residue field at each point.

## References

* [Stacks Project, Tag 0575](https://stacks.math.columbia.edu/tag/0575)
* [Stacks Project, Tag 0576](https://stacks.math.columbia.edu/tag/0576)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The locus of geometrically reduced fibres commutes with arbitrary base change. -/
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
  exact ⟨fun hf => (geometricallyReduced_iff_baseChange_fieldExtension
    (Y.residueField (g y')) (Y'.residueField y')
    (f.fiberToSpecResidueField (g y'))).mpr (MorphismProperty.of_isPullback he hf),
    fun hf => MorphismProperty.of_isPullback hp hf⟩

/-- A fibre which is geometrically reduced over the residue field at its point is reduced. -/
theorem isReduced_fiber_of_geometricallyReduced_fiberToSpecResidueField
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (h : GeometricallyReduced (f.fiberToSpecResidueField y)) :
    IsReduced (f.fiber y) :=
  h.geometrically_isReduced (𝟙 _) (𝟙 _) (f.fiberToSpecResidueField y) IsPullback.of_id_fst

end AlgebraicGeometry

end
