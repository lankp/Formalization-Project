/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicardBasePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback

/-!
# Isomorphic schemes have isomorphic Picard groups

## Main definitions

* `DCAG.Picard.schemePullbackClassAddEquiv`: the pullback along an isomorphism of schemes as an
  isomorphism of Picard groups.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.Picard

/-- The pullback along an isomorphism of schemes is an isomorphism of Picard groups. -/
def schemePullbackClassAddEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : ofScheme Y ≃+ ofScheme X where
  toFun := schemePullbackClass e.hom
  invFun := schemePullbackClass e.inv
  left_inv x := by rw [schemePullbackClass_comp, e.inv_hom_id, schemePullbackClass_id]
  right_inv x := by rw [schemePullbackClass_comp, e.hom_inv_id, schemePullbackClass_id]
  map_add' := schemePullbackClass_add e.hom

/-- The isomorphism `schemePullbackClassAddEquiv e` is the pullback along `e.hom`. -/
@[simp]
theorem schemePullbackClassAddEquiv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : ofScheme Y) :
    schemePullbackClassAddEquiv e x = schemePullbackClass e.hom x :=
  rfl

end DCAG.Picard

end
