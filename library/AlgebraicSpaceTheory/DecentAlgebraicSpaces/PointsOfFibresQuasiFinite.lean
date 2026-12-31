/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PointsOfFibresQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibres
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus

/-!
# Quasi-finite morphisms and the points of a fibre product

Let `W = X ×_Y Z` be a cartesian square of algebraic spaces, and let `x` and `z` be points of `X`
and `Z` with the same image in `Y`. If `X ⟶ Y` is of finite type and quasi-finite at `x`, then only
finitely many points of `W` lie above `x` and `z`.

## Main results

* `AlgebraicGeometry.Space.finite_fibrePoints_of_isFiniteType_of_isQuasiFiniteAt`: the finiteness

## References

* [Stacks Project, Tag 0AC6](https://stacks.math.columbia.edu/tag/0AC6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `W = X ×_Y Z` be a cartesian square of algebraic spaces, and let `x` and `z` be points of
`X` and `Z` with the same image in `Y`. If `X ⟶ Y` is of finite type and quasi-finite at `x`, then
only finitely many points of `W` lie above `x` and `z`. -/
@[stacks 0AC6]
theorem finite_fibrePoints_of_isFiniteType_of_isQuasiFiniteAt
    (D : PointsFibresDiagram B S hS) (x : points B S hS D.X) (z : points B S hS D.Z)
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z)
    (hf : IsFiniteType B S hS D.f) (hx : IsQuasiFiniteAt B S hS D.f x) :
    (fibrePoints D x z h).Finite := by
  let W : AlgebraicSpaces B S hS := ⟨D.W, D.W_isAlgebraicSpace⟩
  let Z : AlgebraicSpaces B S hS := ⟨D.Z, D.Z_isAlgebraicSpace⟩
  let X : AlgebraicSpaces B S hS := ⟨D.X, D.X_isAlgebraicSpace⟩
  let Y : AlgebraicSpaces B S hS := ⟨D.Y, D.Y_isAlgebraicSpace⟩
  have hsq : IsPullback (ObjectProperty.homMk D.p : W ⟶ X) (ObjectProperty.homMk D.q : W ⟶ Z)
      (ObjectProperty.homMk D.f : X ⟶ Y) (ObjectProperty.homMk D.g : Z ⟶ Y) :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) D.isPullback
  refine (finite_setOf_mapsTo_and_isQuasiFiniteAt B S hS D.W_isAlgebraicSpace D.Z_isAlgebraicSpace
    D.q
    ((isFiniteType_isStableUnderBaseChange B S hS).of_isPullback hsq hf) z).subset
      fun w ⟨hwx, hwz⟩ ↦ ⟨hwz, ?_⟩
  exact (setOf_isQuasiFiniteAt_eq_preimage_of_isPullback B S hS hsq hf.1).ge
    (Set.mem_preimage.2 (hwx.symm ▸ hx))

end AlgebraicGeometry.Space

end
