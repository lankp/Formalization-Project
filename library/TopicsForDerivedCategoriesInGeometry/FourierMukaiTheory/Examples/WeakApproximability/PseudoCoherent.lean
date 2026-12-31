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
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.PseudoCoherent

/-!
# The subcategory of pseudo-coherent objects: compact generators

Let `X` be a quasi-compact quasi-separated algebraic space and `T ⊆ |X|` closed with quasi-compact
complement.  The subcategory `𝒯^-_c` of `𝒯 = D_{qc,T}(X)` consists of the objects that a compact
object approximates up to any degree, for a `t`-structure in the preferred equivalence class; it is
the category of the pseudo-coherent complexes with support in `T`
(`standardMinusC_iff_isPseudoCoherent`, [LP26, Lemma 5.9]).  The hypotheses hold for `T = |X|` and
the compact generator.

## Main results

* `DCAG.Examples.standardMinusC_iff_isPseudoCoherent_nonVacuity`: the compact generator lies in
  `𝒯^-_c` and is pseudo-coherent.
* `DCAG.Examples.standardMinusC_iff_of_isNoetherian_nonVacuity`: the same for the description by
  coherent cohomology on a Noetherian space.

## References

* [LP26] Lemma 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AEC, 0AED.
-/

public section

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

/-- `𝒯^-_c` is the category of pseudo-coherent complexes ([LP26, Lemma 5.9]), an example: for every
quasi-compact quasi-separated algebraic space `X` (for instance `X = h_{T₀}` with `T₀` affine,
`AlgebraicSpace.nonVacuity_affine_univ`) and `T = |X|` (closed, with empty hence compact
complement), `𝒯^-_c` contains the compact generator `P` of `D_{qc,T}(X)` ([Stacks, Tag 0AEC]), and
`standardMinusC_iff_isPseudoCoherent` applies to it: `P` is pseudo-coherent. -/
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
