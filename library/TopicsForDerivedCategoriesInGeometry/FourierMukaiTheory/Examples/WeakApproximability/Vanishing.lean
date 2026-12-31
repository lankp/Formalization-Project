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
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.PerfVanishing
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.Supported

/-!
# Vanishing of maps from a compact object to its shifts: affine spaces

On a quasi-compact quasi-separated algebraic space a compact object `G` of `D_qc(X)`, or of
`D_{qc,T}(X)`, has `Hom(G, G[n]) = 0` for `n ≫ 0`; and `Rj_*`, for a quasi-compact open immersion
`j`, preserves coproducts and maps `D^{≤ 0}_qc` into `D^{≤ r}_qc` for some `r`
([LP26, Lemmas 5.5 to 5.7]).  The hypotheses hold for the space of an affine scheme, with support
the whole space.

## Main results

* `DCAG.Examples.exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity`: the vanishing in
  `D_qc(X)`.
* `DCAG.Examples.push_of_isOpenImmersion_nonVacuity`: the direct image along an open immersion.
* `DCAG.Examples.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity`: the vanishing in
  `D_{qc,T}(X)`.

## References

* [LP26] Lemmas 5.5, 5.6 and 5.7.
* [GL26] Lemma A.9.
-/

public section

universe u

namespace DCAG.Examples

section AlgebraicSpace

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 5.5**: on the affine space `X = h_{T₀}` (quasi-compact and
quasi-separated), `D_qc(X)` has a compact object `G`, and
`exists_hom_obj_shift_eq_zero_of_isCompactObject` gives `Hom(G, G[n]) = 0` for `n ≫ 0`. -/
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      IsQuasiSeparatedSpace (Space.representedSpace T₀) ∧
      ∃ G : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Space.representedSpace T₀).1
          (Space.representedSpace T₀).2,
        IsCompactObject.{u} G ∧
          ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G.obj ⟶ G.obj⟦n⟧, f = 0 := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  obtain ⟨-, P, hP, -⟩ :=
    dqcZ_compactlyGenerated_nonVacuity T₀ hT₀
  have hG := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect _ hqc hqs' P.obj).2 hP
  exact ⟨hqc, hqs', P.obj, hG, exists_hom_obj_shift_eq_zero_of_isCompactObject
    _ hqc hqs' P.obj hG⟩

/-- **Non-vacuity of Lemma 5.7**: the identity of the affine space `X = h_{T₀}` is a quasi-compact
open immersion into a quasi-compact space, so `push_of_isOpenImmersion` applies to it. -/
theorem push_of_isOpenImmersion_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ j : Space.representedSpace T₀ ⟶ Space.representedSpace T₀,
      IsOpenImmersion B S hS j.hom ∧ IsQuasiCompact B S hS j.hom ∧
      IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS (Space.representedSpace T₀), Dqc _ E → E.IsLE 0 →
        ((push j).obj E).IsLE r := by
  let j : Space.representedSpace T₀ ⟶ Space.representedSpace T₀ := 𝟙 _
  have hj : IsOpenImmersion B S hS j.hom := isOpenImmersion_of_isIso B S hS _
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_isIso B S hS (𝟙 (Space.representedSpace T₀).1)
  have hX := isQuasiCompact_yoneda_of_compact B S hS T₀ inferInstance
  exact ⟨j, hj, hjqc, hX,
    (push_of_isOpenImmersion j
      hj hjqc hX).2.2.1⟩

end AlgebraicSpace

section PerfVanishing

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology
attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 5.6**: for every quasi-compact quasi-separated algebraic space `X`
(for instance `X = h_{T₀}` with `T₀` affine, `AlgebraicSpace.nonVacuity_affine_univ`) and `T = |X|`
(closed, with empty hence quasi-compact complement), `D_{qc,T}(X)` has a compact object `G'`
(a compact generator, GL26 Lemma A.9, `AlgebraicSpace.dqcZ_compactlyGenerated`), and
`exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ` gives `Hom(G', G'[n]) = 0` for `n ≫ 0`. -/
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    _root_.IsClosed (Set.univ : Set (points B S hS X.1)) ∧
      _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ ∧
      ∃ G' : DqcZ X Set.univ, IsCompactObject.{u} G' ∧
        DCAG.WeakApproximability.IsZeroDetecting G' ∧
        ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G'.obj.obj ⟶ G'.obj.obj⟦n⟧, f = 0 := by
  have hcl : _root_.IsClosed (Set.univ : Set (points B S hS X.1)) := isClosed_univ
  have hco : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  obtain ⟨-, ⟨P, -, hPc, hPg, -⟩, -⟩ :=
    dqcZ_compactlyGenerated X hXqc hXqs Set.univ hcl hco
  exact ⟨hcl, hco, P, hPc, hPg,
    exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ
      X hXqc hXqs Set.univ hcl hco P hPc⟩

end PerfVanishing

end DCAG.Examples
