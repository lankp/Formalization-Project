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
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Involution

/-!
# The duality of relatively quasi-perfect objects: the zero object

For a morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and an
`f`-quasi-perfect `E`, the canonical morphism from `E` to its double dual with respect to `f^×𝒪_X`
is an isomorphism (`isIso_bidualNu_of_isQuasiPerfect`, [GL26, Proposition 5.16]).  The zero object
satisfies the hypotheses.

## Main results

* `DCAG.Examples.isIso_bidualNu_zero`: the hypotheses and the conclusion for the zero object.

## References

* [GL26] Proposition 5.16.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.RelativelyQuasiPerfect
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.RelativelyPerfect
open DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open ZeroObject in
/-- **Non-vacuity of Proposition 5.16**: the zero object is `f`-quasi-perfect, so
`isIso_bidualNu_of_isQuasiPerfect` applies to it; together with
`DCAG.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity` (a
morphism `𝟙` of a quasi-compact quasi-separated affine space satisfying `IsQcqsHom`, with a
coherator), all its hypotheses are met. -/
theorem isIso_bidualNu_zero {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q) :
    IsIso (bidualNu f hf adjY ⟨0, dqc_of_isZero (isZero_zero _)⟩) :=
  isIso_bidualNu_of_isQuasiPerfect f hf adjY _ (isQuasiPerfect_of_isZero f (isZero_zero _))

end DCAG.Examples
