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
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardWA

/-!
# Weak approximability of algebraic spaces: the empty space and affine spaces

The gluing statements along an elementary distinguished square apply to the empty open subspace of a
quasi-separated algebraic space; [LP26, Corollary 1.2] applies to the non-empty space of an affine
scheme.

## Main results

* `DCAG.Examples.satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity`: non-vacuity
  of `satisfiesWA_of_isElementaryDistinguishedSquare`.
* `DCAG.Examples.satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity`:
  non-vacuity of `satisfiesStandardWA_of_isElementaryDistinguishedSquare`.
* `DCAG.Examples.satisfiesWA_of_qcqs_nonVacuity`: Corollary 1.2
  (`cor:weak_approx_spaces`): non-vacuity of `satisfiesWA_of_qcqs`: for an object `T₀` of the site
  with affine, non-empty underlying scheme, the affine algebraic space `X = h_{T₀}` is non-empty
  (it has a point), quasi-compact and quasi-separated, and `X` satisfies W.A. by
  `satisfiesWA_of_qcqs`.
* `DCAG.Examples.satisfiesStandardWA_of_qcqs_nonVacuity`: non-vacuity of
  `satisfiesStandardWA_of_qcqs`.

## References

* [LP26] Corollary 1.2.
-/

public section

universe u

namespace DCAG.Examples

section Basic

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of `satisfiesWA_of_isElementaryDistinguishedSquare`**: there is an elementary
distinguished square of quasi-compact quasi-separated algebraic spaces whose open part and étale
part satisfy W.A., so that every hypothesis of `satisfiesWA_of_isElementaryDistinguishedSquare`
holds: the empty open subspace `X` of any quasi-separated `X₀` (for instance an affine one,
`AlgebraicSpace.nonVacuity_affine_univ`), with the square `(⊤ ⊆ X, ⊤.ι)`.  (For a non-empty example
take `X` affine: every quasi-compact quasi-separated algebraic space satisfies W.A. by
`satisfiesWA_of_qcqs`, [LP26, Corollary 1.2].) -/
theorem satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity
    (X₀ : AlgebraicSpaces B S hS)
    (hX₀qs : IsQuasiSeparatedSpace X₀) :
    ∃ (X : AlgebraicSpaces B S hS) (hsq : IsElementaryDistinguishedSquare B S hS X.2
        (⊤ : Subfunctor X.1) (⊤ : Subfunctor X.1).ι),
      IsQuasiCompactSpace B S hS X.1 ∧ IsQuasiSeparatedSpace X ∧
      IsQuasiCompactSpace B S hS (⊤ : Subfunctor X.1).toFunctor ∧
      IsAbsolutelyQuasiSeparated B S hS (⊤ : Subfunctor X.1).toFunctor ∧
      SatisfiesWA (edsOpen B S hS hsq) ∧ SatisfiesWA (edsEtale B S hS hsq) := by
  let X := emptySpace X₀
  have hXe := isEmpty_points_emptySpace X₀
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X₀.2 (emptySubspace
      X₀).2 (by
      have hr : Set.range (pointsMap B S hS (emptySubspace X₀).1.toFunctor
          (emptySubspace X₀).1.ι) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ ↦ hXe.elim p
      rw [hr]
      exact isCompact_empty)
  have hXqs : IsQuasiSeparatedSpace X :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X.2 hX₀qs
      (isQuasiSeparated_of_mono B S hS (emptySubspace X₀).1.ι inferInstance)
  have hsq := (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top B S hS) X.2
    (isOpenSubspace_top X.2)
  have e : (⊤ : Subfunctor X.1).toFunctor ≅ X.1 := asIso (⊤ : Subfunctor X.1).ι
  have hTe : IsEmpty (points B S hS (⊤ : Subfunctor X.1).toFunctor) :=
    (pointsMap B S hS _ (⊤ : Subfunctor X.1).ι).isEmpty
  refine ⟨X, hsq, hXqc, hXqs, IsQuasiCompactSpace.of_iso B S hS hXqc e.symm,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hsq.isAlgebraicSpace
      hXqs
      (isQuasiSeparated_of_mono B S hS (⊤ : Subfunctor X.1).ι inferInstance),
    satisfiesWA_of_isEmpty _ hTe, satisfiesWA_of_isEmpty _ hTe⟩

end Basic

section StandardWA

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated
open DCAG.WeakApproximability
open _root_.AlgebraicGeometry AlgebraicGeometry.Space

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace DCAG.PreferredEquivalence

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of `satisfiesStandardWA_of_isElementaryDistinguishedSquare`**: as for
`satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity`, the square `(⊤ ⊆ X, ⊤.ι)` on the empty
open subspace `X` of a quasi-separated `X₀` meets every hypothesis, its open and étale parts
satisfying standard W.A. (`satisfiesStandardWA_of_isEmpty`). -/
theorem satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity
    (X₀ : AlgebraicSpaces B S hS)
    (hX₀qs : IsQuasiSeparatedSpace X₀) :
    ∃ (X : AlgebraicSpaces B S hS) (hsq : IsElementaryDistinguishedSquare B S hS X.2
        (⊤ : Subfunctor X.1) (⊤ : Subfunctor X.1).ι),
      IsQuasiCompactSpace B S hS X.1 ∧ IsQuasiSeparatedSpace X ∧
      IsQuasiCompactSpace B S hS (⊤ : Subfunctor X.1).toFunctor ∧
      IsAbsolutelyQuasiSeparated B S hS (⊤ : Subfunctor X.1).toFunctor ∧
      SatisfiesStandardWA (edsOpen B S hS hsq) ∧ SatisfiesStandardWA (edsEtale B S hS hsq) := by
  let X := emptySpace X₀
  have hXe := isEmpty_points_emptySpace X₀
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X₀.2 (emptySubspace
      X₀).2 (by
      have hr : Set.range (pointsMap B S hS (emptySubspace X₀).1.toFunctor
          (emptySubspace X₀).1.ι) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ ↦ hXe.elim p
      rw [hr]
      exact isCompact_empty)
  have hXqs : IsQuasiSeparatedSpace X :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X.2 hX₀qs
      (isQuasiSeparated_of_mono B S hS (emptySubspace X₀).1.ι inferInstance)
  have hsq := (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top B S hS) X.2
    (isOpenSubspace_top X.2)
  have e : (⊤ : Subfunctor X.1).toFunctor ≅ X.1 := asIso (⊤ : Subfunctor X.1).ι
  have hTe : IsEmpty (points B S hS (⊤ : Subfunctor X.1).toFunctor) :=
    (pointsMap B S hS _ (⊤ : Subfunctor X.1).ι).isEmpty
  refine ⟨X, hsq, hXqc, hXqs, IsQuasiCompactSpace.of_iso B S hS hXqc e.symm,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hsq.isAlgebraicSpace
      hXqs
      (isQuasiSeparated_of_mono B S hS (⊤ : Subfunctor X.1).ι inferInstance),
    satisfiesStandardWA_of_isEmpty _ hTe, satisfiesStandardWA_of_isEmpty _ hTe⟩

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), non-vacuity of `satisfiesWA_of_qcqs`: for an
object `T₀` of the site with affine, non-empty underlying scheme, the affine algebraic space `X =
h_{T₀}` is non-empty (it has a point), quasi-compact and quasi-separated, and `X` satisfies W.A. by
`satisfiesWA_of_qcqs`.  Such a `T₀` exists: `exists_bigFppfSite_isAffine_nonempty_terminalObj`. -/
theorem satisfiesWA_of_qcqs_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (hne : Nonempty ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Nonempty (points B S hS (Affine.space T₀).1) ∧
      IsQuasiCompactSpace B S hS (Affine.space T₀).1 ∧
      IsQuasiSeparatedSpace (Affine.space T₀) ∧
      SatisfiesWA (Affine.space T₀) := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  refine ⟨⟨(schemePointsHomeomorph B S hS T₀).symm hne.some⟩, hqc, hqs', ?_⟩
  exact satisfiesWA_of_qcqs
    (Affine.space T₀) hqc hqs'

/-- **Non-vacuity of `satisfiesStandardWA_of_qcqs`**: for an object `T₀` of the site with affine,
non-empty underlying scheme, `X = h_{T₀}` has a point, is quasi-compact and quasi-separated,
and `X` satisfies standard W.A.
Such a `T₀` exists (`exists_bigFppfSite_isAffine_nonempty_terminalObj`, `Spec ℤ`). -/
theorem satisfiesStandardWA_of_qcqs_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (hne : Nonempty ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Nonempty (points B S hS (Affine.space T₀).1) ∧
      IsQuasiCompactSpace B S hS (Affine.space T₀).1 ∧
      IsQuasiSeparatedSpace (Affine.space T₀) ∧
      SatisfiesStandardWA (Affine.space T₀) := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  refine ⟨⟨(schemePointsHomeomorph B S hS T₀).symm hne.some⟩, hqc, hqs', ?_⟩
  exact satisfiesStandardWA_of_qcqs
    (Affine.space T₀) hqc hqs'

end StandardWA

end DCAG.Examples
