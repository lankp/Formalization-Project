/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelDerivedEquivalence

/-!
# Invertible objects of `D(𝒪_X)` are perfect

An object of the derived category of an algebraic space that is invertible for the derived tensor
product is perfect.

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_isInvertible`

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An invertible object of `D(𝒪_X)` is perfect ([Stacks, Tag 0FPY]). -/
theorem isPerfect_of_isInvertible (X : AlgebraicSpaces B S hS) (E : DerivedModules B S hS X.1 X.2)
    (hE : letI := (smallEtaleDerivedTensorProduct B S hS X).monoidal
      IsInvertible E) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E := by
  have h := isPerfect_smallEtaleModelDerivedEquivalence_inverse_obj B S hS X _
    (RingedSite.InvertibleDerived.isPerfect_of_isInvertibleObject _
      ((isInvertible_iff_isInvertibleObject_model X E).1 hE))
  exact RingedSite.IsPerfect.of_iso _ h
    ((smallEtaleModelDerivedEquivalence B S hS X).unitIso.app E).symm

end AlgebraicGeometry.Space
