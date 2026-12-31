/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/BaseChangeLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.BaseChange
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# The Gorenstein locus of a flat morphism locally of finite type

## Main results

* `AlgebraicGeometry.Scheme.Hom.setOf_isGorensteinAt_pullback_eq_preimage_of_locallyOfFiniteType`:
  the Gorenstein locus commutes with base change, stated without a hypothesis on the fibres.

## References

* [Stacks Project, Tag 0E0Q](https://stacks.math.columbia.edu/tag/0E0Q)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `f` be flat and locally of finite type.  Then the Gorenstein locus of the base change of `f`
along any morphism `g` is the inverse image of the Gorenstein locus of `f`.  The fibres are locally
Noetherian since `f` is locally of finite type. -/
@[stacks 0E0Q]
public theorem setOf_isGorensteinAt_pullback_eq_preimage_of_locallyOfFiniteType
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) [Flat f] [LocallyOfFiniteType f] :
    {x' : (pullback f g : Scheme.{u}) |
        IsGorensteinAt (pullback.snd f g)
          (fun y' ↦ LocallyOfFiniteType.isLocallyNoetherian
            ((pullback.snd f g).fiberToSpecResidueField y')) x'} =
      (pullback.fst f g).base ⁻¹'
        {x : X |
          IsGorensteinAt f
            (fun y ↦ LocallyOfFiniteType.isLocallyNoetherian
              (f.fiberToSpecResidueField y)) x} :=
  setOf_isGorensteinAt_pullback_eq_preimage f g _ _

end AlgebraicGeometry.Scheme.Hom
