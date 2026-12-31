/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescentToLimitSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits

/-!
# Descent situations as limit situations

`DescentSituation` has the index as a parameter, `LimitSituation` as a field.

## Main definitions

* `AlgebraicGeometry.Space.DescentSituation.toLimitSituation`: a descent situation as a limit
  situation.

## Main results

* `AlgebraicGeometry.Space.DescentSituation.isAffineHom_limitCone_π_of_isSiteSmall`: the
  projections from the limit are affine.

## References

* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS I)

/-- A descent situation as a limit situation for the vertex of its cone. -/
def toLimitSituation : LimitSituation B S hS D.limitCone.pt where
  I := I
  system := D.system
  isAlgebraicSpace := D.algebraicSpace
  transition_affine := D.transition_affine
  quasiCompact := D.quasiCompact
  quasiSeparated := D.quasiSeparated
  π := D.limitCone.π
  isLimit := D.isLimit
  base := D.base

/-- The index set is the same. -/
@[simp]
theorem toLimitSituation_I : D.toLimitSituation.I = I := rfl

/-- The inverse system is the same. -/
@[simp]
theorem toLimitSituation_system : D.toLimitSituation.system = D.system := rfl

/-- The projections are the same. -/
@[simp]
theorem toLimitSituation_π : D.toLimitSituation.π = D.limitCone.π := rfl

/-- The chosen index is the same. -/
@[simp]
theorem toLimitSituation_base : D.toLimitSituation.base = D.base := rfl

/-- The cone is the same. -/
@[simp]
theorem toLimitSituation_cone : D.toLimitSituation.cone = D.limitCone := rfl

/-- The projections from the limit to the stages are affine, if the system is small for the site. -/
theorem isAffineHom_limitCone_π_of_isSiteSmall (hb : IsSiteSmall B S hS D.system) (i : Iᵒᵖ) :
    IsAffineHom B S hS (D.limitCone.π.app i) :=
  D.toLimitSituation.isAffineHom_π_of_isSiteSmall hb i

end DescentSituation

end AlgebraicGeometry.Space
