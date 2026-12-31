/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Approximable

/-!
# Isomorphisms of algebraic spaces are quasi-affine

The identity of an algebraic space is surjective on points, and every isomorphism is quasi-affine;
so the results on conservative pullbacks and pushforwards apply to them.

## Main results

* `isQuasiAffineHom_of_isIso`: an isomorphism of algebraic spaces is quasi-affine, by base change of
  the identity (Stacks 03WO).

The hypotheses of the results of
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Conservative/` are
satisfied by the
statements of
`FourierMukaiTheory/Examples/AlgebraicSpace/Conservative.lean`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03WO.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An isomorphism of algebraic spaces is quasi-affine: it is the base change of `𝟙` along an
isomorphism (Stacks 03WO, AxiomMath's `IsQuasiAffineHom.of_isPullback`). -/
theorem isQuasiAffineHom_of_isIso {X Y : AlgebraicSpaces B S hS} (e : X ⟶ Y) [IsIso e] :
    IsQuasiAffineHom e := by
  have : IsIso e.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e))
  have sq : IsPullback e.hom e.hom (𝟙 Y.1) (𝟙 Y.1) := IsPullback.of_horiz_isIso ⟨rfl⟩
  exact AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback sq (isQuasiAffineHom_id Y)

end DCAG.AlgebraicSpace
