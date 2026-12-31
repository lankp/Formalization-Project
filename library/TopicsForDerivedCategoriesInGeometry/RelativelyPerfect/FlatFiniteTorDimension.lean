/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimension

/-!
# Flat morphisms have finite tor-dimension

For a flat morphism of algebraic spaces the pullback of modules is exact, so the morphism has finite
tor-dimension.

## Main results

* `DCAG.RelativelyPerfect.hasGlobalFiniteTorDimension_of_isFlatHom`: a flat morphism of
  algebraic spaces has finite tor-dimension.

## References

* [GL26, Remark 4.2].

## Tags

flat morphism, finite tor-dimension, algebraic space
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A flat morphism of algebraic spaces has finite tor-dimension. -/
theorem hasGlobalFiniteTorDimension_of_isFlatHom {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfl : IsFlatHom f) : HasGlobalFiniteTorDimension f :=
  (isRelativelyPerfect_structureDerived_iff f).1 <| isRelativelyPerfect_iff.2
    ⟨qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2), fun _ hA ↦
      Perfectness.dbqc_of_iso (RelativelyQuasiPerfect.leftUnitIso _).symm
        (dbqc_pull_of_isFlat f hfl hA)⟩

end DCAG.RelativelyPerfect
