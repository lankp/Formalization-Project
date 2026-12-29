/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Presentation/Points.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Order.Setoid.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Points of a presentation of an algebraic space

Let `U/R` be an étale presentation of an algebraic space `F` over `S`. The pairs of points of
`U` which come from a point of `R` are exactly the pairs with the same image in `F`, and the
atlas is surjective on points. Together these identify the points of `F` with the quotient of
the points of `U` by that relation.

## Main results

* `AlgebraicGeometry.Space.Presentation.pointsMap_surjective`: the atlas is surjective on
  points.

## Implementation notes

The two results are exactly what is needed to apply `Setoid.ker` and
`Setoid.quotientKerEquivOfSurjective`: the relation is the kernel of the map on points
induced by the atlas, and that map is surjective, so the quotient of `|U|` by the relation is
canonically `|F|`.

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

/-- **Stacks 03BW.** The atlas of a presentation is surjective on points. -/
@[stacks 03BW "surjectivity on points"]
theorem pointsMap_surjective (P : Presentation B S hS F hF) :
    Function.Surjective (pointsMap B S hS (yoneda.obj P.U) P.toSpace) :=
  (surjective_iff_surjective_pointsMap B S hS F hF P.U P.toSpace).mp P.surjective

end Presentation

end AlgebraicGeometry.Space

end
