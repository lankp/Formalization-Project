/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBranchCodimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# Points of represented algebraic spaces

## Main results

* `pointsEquivScheme_symm_pointsMap`: the bijection between the points of a scheme and those of the
  algebraic space it represents is functorial.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- Let `h : U ⟶ W` be a morphism of the site.  The bijection between the points of a scheme and
those of the algebraic space it represents takes `h` to `yoneda.map h`. -/
theorem pointsEquivScheme_symm_pointsMap (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U W : BigFppfOver B S hS} (h : U ⟶ W)
    (a : (BigFppfOver.toScheme B S hS).obj U) :
    pointsMap B S hS (yoneda.obj U) (yoneda.map h) ((pointsEquivScheme B S hS U).symm a) =
      (pointsEquivScheme B S hS W).symm ((BigFppfOver.toScheme B S hS).map h a) :=
  (Equiv.eq_symm_apply _).2 <| (pointsToScheme_pointsMap_yoneda B S hS h _).trans <|
    congrArg _ ((pointsEquivScheme B S hS U).apply_symm_apply a)

end AlgebraicGeometry.Space
