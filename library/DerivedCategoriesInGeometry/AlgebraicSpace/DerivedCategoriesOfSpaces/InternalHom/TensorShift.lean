/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic

/-!
# The derived tensor product and the shift

The functors `M ⊗^L -` and `- ⊗^L M` on the derived category of an algebraic space and on `D_qc`
commute with the shift and are triangulated.

## Main results

* `RelativelyQuasiPerfect.instCommShiftTensorObj`: `M ⊗^L -` on `D(𝒪_X)` commutes with the shifts
  (AxiomMath's `commShift_right`).
* `RelativelyQuasiPerfect.tensorObj_isTriangulated`: `M ⊗^L -` on `D(𝒪_X)` is triangulated
  (AxiomMath's `exact_right`).
* `RelativelyQuasiPerfect.instCommShiftTensorQc`: `M ⊗^L -` on `D_qc(X)` commutes with the shifts.
* `RelativelyQuasiPerfect.tensorQc_isTriangulated`: `M ⊗^L -` on `D_qc(X)` is triangulated.
* `RelativelyQuasiPerfect.instCommShiftTensorFlipObj`: `- ⊗^L E` on `D(𝒪_X)` commutes with the
  shifts (AxiomMath's `commShift_left`).
* `RelativelyQuasiPerfect.tensorFlipObj_isTriangulated`: `- ⊗^L E` on `D(𝒪_X)` is triangulated
  (AxiomMath's `exact_left`).
* `RelativelyQuasiPerfect.instCommShiftTensorQcRight`: `- ⊗^L E` on `D_qc(X)` commutes with the
  shifts.
* `RelativelyQuasiPerfect.tensorQcRight_isTriangulated`: `- ⊗^L E` on `D_qc(X)` is triangulated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
    AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

namespace DCAG.RelativelyQuasiPerfect

/-- `M ⊗^L -` on `D(𝒪_X)` commutes with the shifts (AxiomMath's `commShift_right`). -/
instance instCommShiftTensorObj (M : D B S hS X) : ((AlgebraicSpace.tensor X).obj M).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_right M

/-- `M ⊗^L -` on `D(𝒪_X)` is triangulated (AxiomMath's `exact_right`). -/
instance tensorObj_isTriangulated
    (M : D B S hS X) : ((AlgebraicSpace.tensor X).obj M).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_right M

/-- `M ⊗^L -` on `D_qc(X)` commutes with the shifts. -/
instance instCommShiftTensorQc (M : (Dqc X).FullSubcategory) : (tensorQc M).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).obj M.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X M.obj F.obj M.property
      F.property

/-- `M ⊗^L -` on `D_qc(X)` is triangulated. -/
instance tensorQc_isTriangulated (M : (Dqc X).FullSubcategory) :
    (tensorQc M).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).obj M.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X M.obj F.obj M.property
      F.property

/-- `- ⊗^L E` on `D(𝒪_X)` commutes with the shifts (AxiomMath's `commShift_left`). -/
instance instCommShiftTensorFlipObj
    (E : D B S hS X) : ((AlgebraicSpace.tensor X).flip.obj E).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_left E

/-- `- ⊗^L E` on `D(𝒪_X)` is triangulated (AxiomMath's `exact_left`). -/
instance tensorFlipObj_isTriangulated (E : D B S hS X) :
    ((AlgebraicSpace.tensor X).flip.obj E).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_left E

/-- `- ⊗^L E` on `D_qc(X)` commutes with the shifts. -/
instance instCommShiftTensorQcRight (E : (Dqc X).FullSubcategory) :
    (tensorQcRight E).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).flip.obj E.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X F.obj E.obj F.property
      E.property

/-- `- ⊗^L E` on `D_qc(X)` is triangulated. -/
instance tensorQcRight_isTriangulated (E : (Dqc X).FullSubcategory) :
    (tensorQcRight E).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).flip.obj E.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X F.obj E.obj F.property
      E.property

end DCAG.RelativelyQuasiPerfect
