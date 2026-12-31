/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Invertible

/-!
# Invertible objects: the space of an affine Noetherian scheme

The hypotheses of [GL26b, Lemma 3.1], which tests invertibility on an étale presentation, hold for
the space of an affine locally Noetherian scheme.

## Main results

* `DCAG.Examples.isInvertible_iff_exists_isInvertible_pull_nonVacuity`: non-vacuity of
  [GL26b, Lemma 3.1] (`lem:invertible_via_etale_presentation`): the space of an affine locally
  Noetherian scheme `S` is quasi-compact and quasi-separated; the structure sheaf is an invertible
  object on every algebraic space (`isInvertible_structureObj`).

## References

* [GL26b] Lemma 3.1.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  _root_.AlgebraicGeometry
open AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Mates.monoidalD Mates.pullMonoidal

/-- **Non-vacuity of [GL26b, Lemma 3.1]** (`lem:invertible_via_etale_presentation`): the space of an
affine locally Noetherian scheme `S` is quasi-compact and quasi-separated; the structure sheaf is an
invertible object on every algebraic space (`isInvertible_structureObj`). -/
theorem isInvertible_iff_exists_isInvertible_pull_nonVacuity (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsQuasiSeparatedSpace (baseSpace B S hS) :=
  have hN := isNoetherianSpace_baseSpace B S hS
  ⟨hN.1, hN.2.1⟩

end DCAG.Examples
