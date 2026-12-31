/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Presentation/Points.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs

/-!
# Points of a presentation of an algebraic space

Let `U/R` be an étale presentation of an algebraic space `F`. The points of `F` are the quotient of
the points of `U` by the relation that `R` gives: the relation is the kernel of the map on points,
which is surjective.

## Main results

* `AlgebraicGeometry.Space.Presentation.pointsMap_surjective`: the map `U ⟶ F` of a presentation is
  surjective on points.

## References

* [Stacks Project, Tag 03BW](https://stacks.math.columbia.edu/tag/03BW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

add_to_stacks 03BW "equivalence relation on points" Setoid.ker
add_to_sga "3 IV 3.3.1" "category of sets" Setoid.ker
add_to_sga "4 I 10.9" "special case" Setoid.ker
add_to_stacks 03BW "canonical quotient equivalence" Setoid.quotientKerEquivOfSurjective

namespace Presentation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The map `U ⟶ F` of a presentation is surjective on points. -/
@[stacks 03BW "surjectivity on points"]
theorem pointsMap_surjective (P : Presentation B S hS F hF) :
    Function.Surjective (pointsMap B S hS (yoneda.obj P.U) P.toSpace) :=
  (presheafSurjective_iff_isSurjective_yoneda B S hS F hF P.U P.toSpace).mp P.surjective

end Presentation

end AlgebraicGeometry.Space
