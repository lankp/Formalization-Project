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
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.Conservative
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality

/-!
# Relatively perfect complexes for the identity morphism

The notions and hypotheses of `library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/` are
satisfiable ([GL26, Section 4]). On the affine (quasi-compact, quasi-separated) space `X = h_{T₀}`
of an affine object `T₀` of the site, with `f = 𝟙 X`:

* `𝟙 X` is quasi-compact, quasi-separated, flat, étale, surjective, an open immersion and affine,
  and the square of identities is cartesian;
* `E = 0` is `𝟙`-perfect (`AlgebraicSpace.isRelativelyPerfect_of_isZero`), and so is the nonzero
  object `E = 𝒪_X` (`DCAG.AlgebraicSpace.isRelativelyPerfect_id_structureDerived`), so
  `IsRelativelyPerfect` is not only satisfied by zero objects;
* `PushReflectsBounded (𝟙 X ≫ 𝟙 X)` holds (`pushReflectsBounded_comp_of_factorization`), so the
  predicate is inhabited, and the factorization hypotheses of
  `pushReflectsBounded_comp_of_factorization` and `isRelativelyPerfect_pull_of_factorization` hold
  for `j = p = 𝟙 X`;
* `T₀` is a quasi-compact quasi-separated scheme of the site (`isQcqsScheme_of_isAffine`), and the
  conditions `FlatLocallyRelativelyPerfect`, `EtaleLocallyRelativelyPerfect` hold for `E = 0`;
* `X` is separated (`AlgebraicGeometry.Space.isAbsolutelySeparated_of_isAffineSpace`), so
  `isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated` applies; in particular the
  hypothesis `haffu` of `isRelativelyPerfect_iff_etaleLocally_of_affine_charts` and `hrefl` of
  `isRelativelyPerfect_iff_etaleLocally_of_pushReflectsBounded` are satisfiable (every morphism from
  an affine scheme to a separated space `X` is affine).

So the theorems on the direct image of bounded complexes, on morphisms whose direct image reflects
boundedness, and on the descent of relative perfectness along flat and étale coverings apply to
this example (`nonVacuity_isRelativelyPerfect`).

## Main results

* `DCAG.Examples.id_properties`: the identity of an algebraic space is quasi-compact,
  quasi-separated, étale, flat, surjective, an open immersion and affine.
* `DCAG.Examples.nonVacuity_isRelativelyPerfect`: hypotheses and conclusions of these theorems for
  the identity of an affine space and the zero object.

## References

* [GL26] Corollary 4.7, Theorem 4.8, Lemmas 4.3 and 4.4, Propositions 4.5 and 4.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08GB.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ZeroObject
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The identity of an algebraic space is quasi-compact, quasi-separated, étale, flat, surjective,
an open immersion and affine. -/
theorem id_properties (X : AlgebraicSpaces B S hS) :
    IsQuasiCompact B S hS (𝟙 X : X ⟶ X).hom ∧ IsQuasiSeparated B S hS (𝟙 X : X ⟶ X).hom ∧
      IsEtale B S hS (𝟙 X : X ⟶ X).hom ∧ IsFlatHom (𝟙 X) ∧
      IsSurjective B S hS (𝟙 X : X ⟶ X).hom ∧ IsOpenImmersion B S hS (𝟙 X : X ⟶ X).hom ∧
      IsAffineHom B S hS (𝟙 X : X ⟶ X).hom := by
  obtain ⟨hoi, hqc, haff, -⟩ := nonVacuity_isZero_of_isZero_push_of_factorization X
  have hét : IsEtale B S hS (𝟙 X : X ⟶ X).hom := isEtale_id B S hS X.1
  exact ⟨hqc, WeakApproximability.isQuasiSeparated_of_isOpenImmersion (𝟙 X) hoi, hét,
    isFlat_of_isEtale B S hS hét, AlgebraicSpace.isSurjective_id X, hoi, haff⟩

/-- The theorems on relatively perfect complexes ([GL26, Lemma 4.3 to Theorem 4.8]) are not empty:
on the affine space `X = h_{T₀}` with `f = 𝟙 X` and `E = 0`, every hypothesis of
`dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`, `pushReflectsBounded_comp_of_factorization`,
`isRelativelyPerfect_pull_of_factorization`, `isRelativelyPerfect_of_pull_of_isPullback`,
`isRelativelyPerfect_of_flatLocally` and
`isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated` holds, and their conclusions follow.
-/
theorem nonVacuity_isRelativelyPerfect (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (yonedaSpace B S hS T₀).1 ∧
      IsQuasiSeparatedSpace (yonedaSpace B S hS T₀) ∧ IsQcqsScheme T₀ ∧
      -- the direct image of a bounded complex is bounded
      Dbqc (yonedaSpace B S hS T₀) ((push (𝟙 (yonedaSpace B S hS T₀))).obj 0) ∧
      -- the direct image reflects boundedness, for `j = p = 𝟙`
      PushReflectsBounded (𝟙 (yonedaSpace B S hS T₀) ≫ 𝟙 (yonedaSpace B S hS T₀)) ∧
      -- relative perfectness under base change, for `s = 𝟙 ≫ 𝟙` and the square of projections
      IsRelativelyPerfect
        (pullback.snd (𝟙 (yonedaSpace B S hS T₀))
          (𝟙 (yonedaSpace B S hS T₀) ≫ 𝟙 (yonedaSpace B S hS T₀)))
        ((pull (pullback.fst (𝟙 (yonedaSpace B S hS T₀))
          (𝟙 (yonedaSpace B S hS T₀) ≫ 𝟙 (yonedaSpace B S hS T₀)))).obj 0) ∧
      -- relative perfectness, and its form on flat coverings by schemes
      IsRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀)) (0 : D B S hS (yonedaSpace B S hS T₀)) ∧
      FlatLocallyRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀))
        (0 : D B S hS (yonedaSpace B S hS T₀)) ∧
      -- relative perfectness is étale local
      (IsRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀)) (0 : D B S hS (yonedaSpace B S hS T₀)) ↔
        EtaleLocallyRelativelyPerfect (𝟙 (yonedaSpace B S hS T₀))
          (0 : D B S hS (yonedaSpace B S hS T₀))) := by
  set X := yonedaSpace B S hS T₀ with hX
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hT₀).1
  have hXqs : IsQuasiSeparatedSpace X :=
    (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS) T₀ hT₀
  obtain ⟨hqc, hqs, hét, hfl, hsurj, hoi, hafi⟩ := id_properties X
  have h0 : IsRelativelyPerfect (𝟙 X) (0 : D B S hS X) :=
    isRelativelyPerfect_of_isZero _ (isZero_zero _)
  have hD0 : Dqc X (0 : D B S hS X) := dqc_of_isZero (isZero_zero _)
  have hcomp : (𝟙 X ≫ 𝟙 X) = 𝟙 X := Category.id_comp _
  have hflat : FlatLocallyRelativelyPerfect (𝟙 X) (0 : D B S hS X) :=
    fun U V p q g _ _ _ _ _ _ _ ↦
      isRelativelyPerfect_of_isZero g (isZero_pull_obj q (isZero_zero _))
  refine ⟨hXqc, hXqs, isQcqsScheme_of_isAffine hT₀,
    dbqc_push_of_isQuasiCompact_of_isQuasiSeparated (𝟙 X) hqc hqs hXqc
      (dbqc_of_isZero (isZero_zero _)),
    pushReflectsBounded_comp_of_factorization (𝟙 X) (𝟙 X) hoi hqc hafi,
    isRelativelyPerfect_pull_of_factorization
      (𝟙 X) (𝟙 X) (𝟙 X) hoi hqc hafi (IsPullback.of_hasPullback _ _) (hcomp ▸ hqc)
      (hcomp ▸ hqs) hXqc (hcomp ▸ hfl) h0,
    isRelativelyPerfect_of_pull_of_isPullback (𝟙 X) (𝟙 X) (IsPullback.of_hasPullback _ _) hfl
      hsurj hD0 (isRelativelyPerfect_of_isZero _ (isZero_pull_obj _ (isZero_zero _))),
    hflat, ?_⟩
  -- Theorem 4.8: the affine `X` is separated
  exact isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated
    (𝟙 X) hXqc
    (Space.isAbsolutelySeparated_of_isAffineSpace B S hS
      ⟨T₀, hT₀, ⟨Iso.refl _⟩⟩) hqc hD0

end DCAG.Examples
