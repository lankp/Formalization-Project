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
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity

/-!
# Conservative pullbacks and pushforwards: the identity morphism

The identity of an algebraic space is faithfully flat, smooth and quasi-affine, so the statements on
conservative pullbacks along such morphisms apply to it, and those on pushforwards along a
quasi-compact open immersion followed by an affine morphism; the space of an affine scheme satisfies
the hypotheses of the statement that pushforward along a quasi-affine morphism is conservative.

## Main results

* `DCAG.Examples.nonVacuity_faithfullyFlat`: `𝟙 X` is
  faithfully flat (flat and surjective), and `D_qc(X)` contains the zero object: the hypotheses
  under which `Lf^*` detects zero objects (Lemmas 2.14 and 2.15).
* `DCAG.Examples.nonVacuity_tfae_isZero_pull`: `𝟙 X` is smooth and surjective, as condition (3) of
  Lemma 2.15 asks of a cover.
* `DCAG.Examples.nonVacuity_isQuasiAffineHom_of_comp_of_diagonal`: `g = f = h = 𝟙 X` satisfy
  `g ≫ f = h` with `h` and the diagonal of `f` quasi-affine, the hypotheses of
  `isQuasiAffineHom_of_comp_of_diagonal` (Lemma 2.18).
* `DCAG.Examples.nonVacuity_isZero_of_isZero_push_of_factorization`: non-vacuity of
  `isZero_of_isZero_push_of_factorization`.
* `DCAG.Examples.nonVacuity_isZero_of_isZero_push_of_isQuasiAffineHom`: non-vacuity of
  `isZero_of_isZero_push_of_isQuasiAffineHom` (Lemma 3.2).

## References

* [GL26] Lemma 3.2, Lemmas 2.14, 2.15 and 2.18.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject
open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A faithfully flat morphism**: `𝟙 X` is flat and surjective, and `D_qc(X)` contains the zero
object, the hypotheses under which `Lf^*` detects zero objects ([GL26, Lemmas 2.14 and 2.15]). -/
theorem nonVacuity_faithfullyFlat (X : AlgebraicSpaces B S hS) :
    IsFlatHom (𝟙 X) ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom ∧
      Dqc X (0 : D B S hS X) :=
  ⟨AlgebraicGeometry.Space.isFlat_of_isSmooth B S hS _ (isSmooth_id B S hS X.2), isSurjective_id X,
    dqc_of_isZero (isZero_zero _)⟩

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
    isAffineHom_id X.1, dqc_of_isZero (isZero_zero _)⟩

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
  ⟨isQuasiAffineHom_id _, h.1, h.2.1, dqc_of_isZero (isZero_zero _)⟩

/-- The base `S` is an algebraic space to which all of the above applies. -/
example :
    IsFlatHom (𝟙 (baseSpace B S hS)) ∧
      IsQuasiAffineHom (pullback.diagonal (𝟙 (baseSpace B S hS))) :=
  ⟨(nonVacuity_faithfullyFlat _).1, (nonVacuity_isQuasiAffineHom_of_comp_of_diagonal _).2.2⟩

end DCAG.Examples
