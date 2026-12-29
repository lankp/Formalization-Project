/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/DeformationFiniteOrder/Diagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# Flat deformation diagrams

A *flat deformation diagram* is a morphism of thickenings from `X ⊂ X'` to `Y ⊂ Y'` over a
thickening `S ⊂ S'` of the base, in which the ambient target `Y'` is locally of finite type over
`S'`, the ambient source `X'` is flat and locally of finite presentation over `S'`, and both
unprimed schemes are the base changes of their primed counterparts along `S ⟶ S'`. This is the
standing situation in which the properties of `X ⟶ Y` and of its deformation `X' ⟶ Y'` are
compared.

The first thing one wants about such a diagram is that it does not change the fibres: the fibre
of `X' ⟶ Y'` over a point of `Y'` is canonically the fibre of `X ⟶ Y` over the corresponding
point of `Y`, because the source square is cartesian and the target thickening is a bijection on
points with isomorphisms on residue fields.

## Main results

* `DCAG.Thickenings.isIso_residueFieldMap_of_surjective_stalkMap`: a morphism of schemes whose
  stalk map at a point is surjective induces an isomorphism on residue fields there.

## Implementation notes

The morphisms from `X` and `X'` to the bases are the composites through `Y` and `Y'`. The two
base-change identifications are recorded as cartesian squares by `CategoryTheory.IsPullback`,
so that no isomorphism to a particular pullback object has to be chosen.

The identification of fibres is likewise formulated as `IsIso` for the canonical pullback
comparison map rather than by exhibiting an inverse. Every point of the thickened target is the
image of a unique point of the original target, since the target thickening is a closed immersion
and surjective on points.

## References

* [Stacks Project, Tag 0CF4](https://stacks.math.columbia.edu/tag/0CF4)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Thickenings

/-- A morphism of schemes which is surjective on the stalk at a point induces an isomorphism of
residue fields at that point: the induced map of residue fields is a map of fields, hence
injective, and it is surjective because the residue maps are. -/
theorem isIso_residueFieldMap_of_surjective_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (h : Function.Surjective (f.stalkMap x)) : IsIso (f.residueFieldMap x) :=
  (ConcreteCategory.isIso_iff_bijective (f.residueFieldMap x)).2 ⟨
    RingHom.injective (f.residueFieldMap x).hom, by
      intro a
      obtain ⟨r, hr⟩ := X.residue_surjective x a
      obtain ⟨s, hs⟩ := h r
      refine ⟨Y.residue (f x) s, ?_⟩
      change (f.residueFieldMap x).hom ((Y.residue (f x)).hom s) = a
      rw [← RingHom.comp_apply]
      change (Y.residue (f x) ≫ f.residueFieldMap x) s = a
      rw [Scheme.residue_residueFieldMap]
      change (X.residue x).hom ((f.stalkMap x).hom s) = a
      rw [hs, hr]⟩

end DCAG.Thickenings

end
