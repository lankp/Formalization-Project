/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalGenericStalk
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.OpenCharts

/-!
# Birational morphisms and codimension zero

## Main results

* `AlgebraicGeometry.Space.localRingDimension_eq_zero_of_isBirational`: a birational morphism of
  decent algebraic spaces maps points of codimension `0` to points of codimension `0`.

## References

* [Stacks Project, Tag 0ABV](https://stacks.math.columbia.edu/tag/0ABV)
* [Stacks Project, Tag 0ACV](https://stacks.math.columbia.edu/tag/0ACV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A birational morphism of decent algebraic spaces maps points of codimension `0`, which are the
generic points of the irreducible components (Stacks 0ABV), to points of codimension `0`. -/
theorem localRingDimension_eq_zero_of_isBirational (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (hXdec : IsDecentSpace B S hS X) (hYdec : IsDecentSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsBirational B S hS hX hY hXdec hYdec hfiniteX hfiniteY f)
    (x : points B S hS X) (hx : localRingDimension B S hS x = 0) :
    localRingDimension B S hS (pointsMap B S hS X f x) = 0 :=
  (mem_genericPoints_iff_localRingDimension_eq_zero B S hS hY hYdec _).1
    ((hf.bijOn B S hS hX hY hXdec hYdec hfiniteX hfiniteY).mapsTo
      ((mem_genericPoints_iff_localRingDimension_eq_zero B S hS hX hXdec x).2 hx))

end AlgebraicGeometry.Space

end
