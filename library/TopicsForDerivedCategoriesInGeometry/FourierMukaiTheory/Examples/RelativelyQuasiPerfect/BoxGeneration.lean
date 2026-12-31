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
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.NonVacuity

/-!
# Generation by box products: affine spaces

If `P₁` and `P₂` compactly generate `D_qc(Y₁)` and `D_qc(Y₂)`, then `Lg₁^*P₁ ⊗^L Lg₂^*P₂` compactly
generates `D_qc(Y₁ ×_T Y₂)`, with `g₁` and `g₂` the projections (`isCompactGeneratorQc_boxObj`,
[GL26, Lemma 5.4]).  The hypotheses of this theorem, and of the statements its proof uses, hold for
the identities of the space of an affine scheme.

## Main results

* `DCAG.Examples.isCompactGeneratorQc_boxObj_nonVacuity`: at an affine `X = h_{T₀}`, with
  `T = Y₁ = Y₂ = X` and `f₁ = f₂ = 𝟙`, the hypotheses of
  `isCompactGeneratorQc_boxObj_of_isAffineHom` hold (`X` is qcqs, `𝟙` is affine, compact generators
  exist by `exists_isCompactGeneratorQc`), and the lemma gives a compact generator
  `Lg₁^*P ⊗^L Lg₂^*P` of `D_qc(X ×_X X)`.
* `DCAG.Examples.isCompactGeneratorQc_boxObj_of_factorization_nonVacuity`: the hypotheses of
  `isCompactGeneratorQc_boxObj_of_factorization` hold.
* `DCAG.Examples.isZero_of_orthogonal_box_unit_iff_nonVacuity`: the hypotheses of
  `isZero_of_orthogonal_box_unit_iff` hold.

## References

* [GL26] Lemma 5.4.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.RelativelyQuasiPerfect
open DCAG.AlgebraicSpace

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 5.4** (`lem:neeman2023cor5_10`): at an affine `X = h_{T₀}`, with
`T = Y₁ = Y₂ = X` and `f₁ = f₂ = 𝟙`, the hypotheses of `isCompactGeneratorQc_boxObj_of_isAffineHom`
hold (`X` is qcqs, `𝟙` is affine, compact generators exist by `exists_isCompactGeneratorQc`), and
the lemma gives a compact generator `Lg₁^*P ⊗^L Lg₂^*P` of `D_qc(X ×_X X)`. -/
theorem isCompactGeneratorQc_boxObj_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Space.representedSpace T₀).1
        (Space.representedSpace T₀).2, IsCompactGeneratorQc P ∧
      ∃ hG : Dqc (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀)))
          (boxObj (𝟙 _) (𝟙 _) (qcObj P) (qcObj P)),
        IsCompactGeneratorQc (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS
          (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀))).1
          (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀))).2) :=
            by
  set X := Space.representedSpace T₀
  obtain ⟨hXqc, hXqs, -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hXqs
  exact ⟨P, hP, isCompactGeneratorQc_boxObj_of_isAffineHom
    (𝟙 X) (𝟙 X) (isAffineHom_id X.1) hXqs hXqc hXqs hXqc
    hXqs P P hP hP⟩

/-- **Non-vacuity of `isCompactGeneratorQc_boxObj_of_factorization`**: at an affine `X = h_{T₀}`,
with `T = Y₁ = Y₂ = U = P = X` and `f₁ = f₂ = s = j = p = 𝟙`, every hypothesis is met (`𝟙` is étale,
surjective, a quasi-compact open immersion and affine), and the lemma applies. -/
theorem isCompactGeneratorQc_boxObj_of_factorization_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Space.representedSpace T₀).1
        (Space.representedSpace T₀).2, IsCompactGeneratorQc P ∧
      ∃ hG : Dqc (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀)))
          (boxObj (𝟙 _) (𝟙 _) (qcObj P) (qcObj P)),
        IsCompactGeneratorQc (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS
          (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀))).1
          (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀))).2) :=
            by
  set X := Space.representedSpace T₀
  obtain ⟨hXqc, hXqs, -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hXqs
  exact ⟨P, hP, isCompactGeneratorQc_boxObj_of_factorization
    (𝟙 X) (𝟙 X) hXqs hXqc hXqs hXqc hXqs P P hP hP
    (𝟙 X) (isEtale_id B S hS X.1) (AlgebraicSpace.isSurjective_id X) hXqc hXqs (𝟙 X) (𝟙 X)
    (isOpenImmersion_of_isIso B S hS (𝟙 X.1))
      ((AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS)
        X.2 hXqs hXqc _)
    (isAffineHom_id X.1) rfl⟩

/-- **Non-vacuity of `isZero_of_orthogonal_box_unit_iff`**: at an affine `X = h_{T₀}` with
`a = f₂ = 𝟙` and `P₂` a compact generator of `D_qc(X)`, the hypotheses hold (the projection
`X ×_X X ⟶ X` is quasi-compact and quasi-separated), so the equivalence holds there. -/
theorem isZero_of_orthogonal_box_unit_iff_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Space.representedSpace T₀).1
        (Space.representedSpace T₀).2, IsCompactGeneratorQc P ∧
      ((∀ N : D B S hS (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace
        T₀))), Dqc _ N →
        (∀ (n : ℤ) (g : (boxObj (𝟙 _) (𝟙 _) (structureDerived (Space.representedSpace T₀))
            (qcObj P))⟦n⟧ ⟶
          N),
          g = 0) → IsZero N) ↔
      (∀ N : D B S hS (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace
        T₀))), Dqc _ N →
        IsZero ((push (pullback.snd (𝟙 (Space.representedSpace T₀)) (𝟙
          (Space.representedSpace T₀)))).obj N) →
          IsZero N)) := by
  set X := Space.representedSpace T₀
  obtain ⟨hXqc, hXqs, -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hXqs
  obtain ⟨hWqc, hWqs⟩ := isQuasiCompactSpace_and_isAbsolutelyQuasiSeparated_pullback (𝟙 X) (𝟙 X)
    hXqs hXqc hXqs hXqc hXqs
  exact ⟨P, hP, isZero_of_orthogonal_box_unit_iff (𝟙 X) (𝟙 X) (qcObj P) hP.2
    ((AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) X.2
      hXqs hWqc _)
      ((AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      (pullback (𝟙 X) (𝟙 X)).2 hWqs _)⟩

end DCAG.Examples
