/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
import Preliminaries.MoreOnAlgebra.FiniteTorDimension
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity

/-!
# Conservative pullbacks and pushforwards: the identity morphism

The identity of an algebraic space satisfies the hypotheses of [GL26, Lemmas 2.14, 2.15 and 2.18]
and of the statements on pushforwards along a quasi-compact open immersion followed by an affine
morphism; the space of an affine scheme satisfies those of [GL26, Lemma 3.2].

## Main results

* `DCAG.Examples.nonVacuity_faithfullyFlat`: non-vacuity of Lemmas 2.14 and 2.15: `𝟙 X` is
  faithfully flat (flat and surjective), and `D_qc(X)` contains the zero object.
* `DCAG.Examples.nonVacuity_tfae_isZero_pull`: non-vacuity of condition (3) of Lemma 2.15:
  `𝟙 X` is smooth and surjective.
* `DCAG.Examples.nonVacuity_isQuasiAffineHom_of_comp_of_diagonal`: non-vacuity of Lemma
  2.18: `g = f = h = 𝟙 X` satisfy its hypotheses.
* `DCAG.Examples.nonVacuity_isZero_of_isZero_push_of_factorization`: non-vacuity of
  `isZero_of_isZero_push_of_factorization`.
* `DCAG.Examples.nonVacuity_isZero_of_isZero_push_of_isQuasiAffineHom`: non-vacuity of
  `isZero_of_isZero_push_of_isQuasiAffineHom` (Lemma 3.2).

## References

* [GL26] Lemma 3.2, Lemmas 2.14, 2.15 and 2.18.
-/

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject
open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemmas 2.14 and 2.15**: `𝟙 X` is faithfully flat (flat and surjective),
and `D_qc(X)` contains the zero object. -/
theorem nonVacuity_faithfullyFlat (X : AlgebraicSpaces B S hS) :
    IsFlatHom (𝟙 X) ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom ∧
      Dqc X (0 : D B S hS X) :=
  ⟨AlgebraicGeometry.Space.isFlat_of_isSmooth B S hS _ (isSmooth_id B S hS X.2), isSurjective_id X,
    Dqc_of_isZero (isZero_zero _)⟩

/-- **Non-vacuity of condition (3) of Lemma 2.15**: `𝟙 X` is smooth and surjective. -/
theorem nonVacuity_tfae_isZero_pull (X : AlgebraicSpaces B S hS) :
    IsSmooth B S hS (𝟙 X : X ⟶ X).hom ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom :=
  ⟨isSmooth_id B S hS X.2, isSurjective_id X⟩

/-- **Non-vacuity of Lemma 2.18**: `g = f = h = 𝟙 X` satisfy its hypotheses. -/
theorem nonVacuity_isQuasiAffineHom_of_comp_of_diagonal (X : AlgebraicSpaces B S hS) :
    (𝟙 X ≫ 𝟙 X = 𝟙 X) ∧ IsQuasiAffineHom (𝟙 X) ∧
      IsQuasiAffineHom (pullback.diagonal (𝟙 X)) :=
  ⟨Category.id_comp _, isQuasiAffineHom_id X, isQuasiAffineHom_of_isIso _⟩

/-- **Non-vacuity of `isZero_of_isZero_push_of_factorization`**: `j = p = 𝟙 X` is a quasi-compact
open immersion followed by an affine morphism, and `D_qc(X)` contains the zero object. -/
theorem nonVacuity_isZero_of_isZero_push_of_factorization (X : AlgebraicSpaces B S hS) :
    IsOpenImmersion B S hS (𝟙 X : X ⟶ X).hom ∧ IsQuasiCompact B S hS (𝟙 X : X ⟶ X).hom ∧
      IsAffineHom B S hS (𝟙 X : X ⟶ X).hom ∧ Dqc X (0 : D B S hS X) := by
  have : IsIso (𝟙 X : X ⟶ X).hom := (inferInstance : IsIso (𝟙 X.1))
  exact ⟨Space.isOpenImmersion_of_isIso B S hS _, Space.isQuasiCompact_of_isIso B S hS _,
    isAffineHom_id X.1, Dqc_of_isZero (isZero_zero _)⟩

variable (B S hS) in
/-- **Non-vacuity of `isZero_of_isZero_push_of_isQuasiAffineHom`** (Lemma 3.2): for an affine
object `T₀` of the site, the represented algebraic space is quasi-compact and quasi-separated, its
identity is quasi-affine, and `D_qc` contains `0`. -/
theorem nonVacuity_isZero_of_isZero_push_of_isQuasiAffineHom (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiAffineHom (𝟙 (Space.representedSpace T₀)) ∧
      IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      IsQuasiSeparatedSpace (Space.representedSpace T₀) ∧
      Dqc (Space.representedSpace T₀) (0 : D B S hS (Space.representedSpace T₀)) :=
  have h := nonVacuity_affine_univ T₀ hT₀
  ⟨isQuasiAffineHom_id _, h.1, h.2.1, Dqc_of_isZero (isZero_zero _)⟩

/-- The base `S` is an algebraic space to which all of the above applies. -/
example :
    IsFlatHom (𝟙 (baseSpace B S hS)) ∧
      IsQuasiAffineHom (pullback.diagonal (𝟙 (baseSpace B S hS))) :=
  ⟨(nonVacuity_faithfullyFlat _).1, (nonVacuity_isQuasiAffineHom_of_comp_of_diagonal _).2.2⟩

end DCAG.Examples
