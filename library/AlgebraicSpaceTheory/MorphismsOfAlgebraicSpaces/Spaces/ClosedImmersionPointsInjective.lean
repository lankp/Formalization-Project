/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionPointsInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Closed immersions are injective on points

A closed immersion of algebraic spaces is a monomorphism. Therefore it is injective on points.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 06RV](https://stacks.math.columbia.edu/tag/06RV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A closed immersion is injective on points. -/
theorem pointsMap_injective_of_isClosedImmersion
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : IsClosedImmersion B S hS f) :
    Function.Injective (pointsMap B S hS F f) :=
  have : Mono f := mono_of_isClosedImmersion B S hS f hf
  pointsMap_injective_of_mono B S hS f

/-- A closed immersion of algebraic spaces is injective on points. -/
theorem pointsMap_hom_injective_of_isClosedImmersion {X Y : AlgebraicSpaces B S hS}
    (i : Y ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    Function.Injective (pointsMap B S hS Y.1 i.hom) :=
  pointsMap_injective_of_isClosedImmersion B S hS i.hom hi

end AlgebraicGeometry.Space

end
