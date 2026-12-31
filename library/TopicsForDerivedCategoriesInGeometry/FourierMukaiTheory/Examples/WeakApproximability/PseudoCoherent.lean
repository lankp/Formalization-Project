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
import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import SchemeTheory.Divisors.AssociatedPoints.Vanishing
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.PseudoCoherent

/-!
# The subcategory of pseudo-coherent objects: compact generators

The hypotheses of [LP26, Lemma 5.9] hold with support the whole space, for the compact generator of
the derived category of a quasi-compact quasi-separated algebraic space.

## Main results

* `DCAG.Examples.standardMinusC_iff_isPseudoCoherent_nonVacuity`: non-vacuity of Lemma 5.9
  (first claim).
* `DCAG.Examples.standardMinusC_iff_of_isNoetherian_nonVacuity`: non-vacuity of the
  Noetherian clauses of Lemma 5.9.

## References

* [LP26] Lemma 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AEC, 0AED.
-/

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open scoped ZeroObject
open DCAG.WeakApproximability

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (X : AlgebraicSpaces B S hS)

/-- **Non-vacuity of Lemma 5.9** (first claim): for every quasi-compact quasi-separated algebraic
space `X` (for instance `X = h_{T₀}` with `T₀` affine, `AlgebraicSpace.nonVacuity_affine_univ`) and
`T = |X|` (closed, with empty hence compact complement), `𝒯^-_c` contains the compact generator
`P` of `D_{qc,T}(X)` (Stacks 0AEC, 0AED), and `standardMinusC_iff_isPseudoCoherent` applies to it:
`P` is pseudo-coherent. -/
theorem standardMinusC_iff_isPseudoCoherent_nonVacuity
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsQuasiSeparatedSpace X) :
    _root_.IsClosed (Set.univ : Set (points B S hS X.1)) ∧
      _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ ∧
      ∃ E : DqcZ X Set.univ, standardMinusC X Set.univ E ∧
        (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj := by
  have hcl : _root_.IsClosed (Set.univ : Set (points B S hS X.1)) := isClosed_univ
  have hco : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  obtain ⟨P, -, hPc, -⟩ := exists_perfect_compact_generator X hqc
    hqs Set.univ hcl hco
  have hP := standardMinusC_of_isCompactObject X Set.univ P hPc
  exact ⟨hcl, hco, P, hP,
    (standardMinusC_iff_isPseudoCoherent X hqc hqs Set.univ hcl hco
      P).1 hP⟩

/-- **Non-vacuity of the Noetherian clauses of Lemma 5.9**: over an affine, locally Noetherian base
scheme `S` (for instance `S = Spec ℤ`), the base `S` is a Noetherian algebraic space
(`AlgebraicSpace.isNoetherianSpace_baseSpace`), and with `T = |S|`, `𝒯^-_c` contains the compact
generator `P` of `D_{qc,T}(S)`, which `standardMinusC_iff_of_isNoetherian` places in
`D^-_{coh,T}(S)`. -/
theorem standardMinusC_iff_of_isNoetherian_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
      ∃ E : DqcZ (AlgebraicSpace.baseSpace B S hS) Set.univ, standardMinusC
        (AlgebraicSpace.baseSpace B S hS) Set.univ E ∧
        DerivedCategoryB.IsBoundedAbove E.obj.obj ∧
        ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
          ((DerivedCategory.homologyFunctor
            (Space.Modules.{u, u} B S hS (AlgebraicSpace.baseSpace B S hS).1
              (AlgebraicSpace.baseSpace B S hS).2) i).obj
              E.obj.obj) := by
  have hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1 :=
    AlgebraicSpace.isNoetherianSpace_baseSpace B S hS
  obtain ⟨hcl, hco, P, hP, -⟩ := standardMinusC_iff_isPseudoCoherent_nonVacuity
    (AlgebraicSpace.baseSpace B S hS)
    hN.1 hN.2.1
  exact ⟨hN, P, hP, (standardMinusC_iff_of_isNoetherian (AlgebraicSpace.baseSpace B S hS)
    hN Set.univ hcl hco P).1 hP⟩

end DCAG.Examples
