/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors

/-!
# The derived pushforward and the shifts

For a morphism `f : X ⟶ Y` of algebraic spaces the derived pushforward `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)`
commutes with the shifts and is a triangulated functor.

## Main definitions

* `DCAG.AlgebraicSpace.instCommShiftPush`: the compatibility of `Rf_*` with the shifts.

## Main results

* `DCAG.AlgebraicSpace.push_isTriangulated`: `Rf_*` is triangulated.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- `Rf_*` commutes with the shifts, as a total right derived functor (AxiomMath). -/
instance instCommShiftPush (f : X ⟶ Y) : (push f).CommShift ℤ :=
  inferInstanceAs ((smallEtaleDerivedModulePushforward B S hS f).CommShift ℤ)

/-- `Rf_*` is triangulated: it is the right adjoint of the triangulated functor `Lf^*`, and the
adjunction is compatible with the shifts (AxiomMath's
`smallEtaleDerivedModuleAdjunction_commShift`). -/
instance push_isTriangulated (f : X ⟶ Y) : (push f).IsTriangulated :=
  (smallEtaleDerivedModuleAdjunction B S hS f).isTriangulated_rightAdjoint

end DCAG.AlgebraicSpace
