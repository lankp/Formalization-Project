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
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.LocallySmall
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Recollement

/-!
# Recollements of derived categories with support: affine spaces

An open immersion `j : U ⟶ X` gives the recollement `D_qc(U) → D_qc(X) → D_{qc,X∖U}(X)`
(`exists_recollement_dqcZ_of_isOpenImmersion`, [GL26, Lemma A.4]).  For an elementary distinguished
square with étale part `f : V ⟶ X`, `Lf^*` and `Rf_*` are inverse equivalences between the complexes
with support outside `U` (`isIso_edsAdj_unit_counit_and_tExact`, [GL26, Lemma A.6]).  The hypotheses
of both hold for the identity of the space of an affine scheme, and the recollement so obtained has
weakly approximable outer terms.

## Main results

* `DCAG.Examples.isIso_edsAdj_unit_counit_and_tExact_nonVacuity`: the hypotheses of
  `isIso_edsAdj_unit_counit_and_tExact`.
* `DCAG.Examples.exists_recollement_dqcZ_of_isOpenImmersion_nonVacuity`: non-vacuity of
  `exists_recollement_dqcZ_of_isOpenImmersion`.
* `DCAG.Examples.exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity`: non-vacuity of
  `exists_hom_shift_eq_zero_of_recollement_dqcZ`.
* `DCAG.Examples.exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity_affine`:
  non-vacuity, an instance: at `X = h_{T₀}` with `T₀` affine (`hX`, satisfied by `rfl`), `X` is
  quasi-compact and quasi-separated, so `exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity`
  applies; such `T₀` exist over `Spec ℤ` (`exists_bigFppfSite_isAffine_nonempty_terminalObj`).

## References

* [GL26] Lemma A.9, Lemmas A.4 and A.6.
* [LP26] Corollary 1.2.
-/

public section

universe u

namespace DCAG.Examples

section

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace DCAG.WeakApproximability.RecollementOfAdjoints

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open CategoryTheory.Triangulated

/-- **Non-vacuity of `isIso_edsAdj_unit_counit_and_tExact`**: at an affine `X = h_{T₀}` (for
instance the base `S` itself
when `S` is affine), the open subspace `⊤ ⊆ X` and the identity `⊤.ι` form an elementary
distinguished square (`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top`), and every
hypothesis of `isIso_edsAdj_unit_counit_and_tExact` holds for it with `W = ∅` (`X`
quasi-separated, `V = ⊤ ≅ X` quasi-compact and quasi-separated). -/
theorem isIso_edsAdj_unit_counit_and_tExact_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ hsq : IsElementaryDistinguishedSquare B S hS (Space.representedSpace T₀).2
        (⊤ : Subfunctor (Space.representedSpace T₀).1) (⊤ : Subfunctor
          (Space.representedSpace T₀).1).ι,
      (QcohDerived B S hS (Space.representedSpace T₀)).IsTriangulated ∧
      (QcohDerived B S hS (edsEtale B S hS hsq)).IsTriangulated ∧
      (∀ T, ObjectProperty.IsTriangulated
        (CohomologySupportedOn B S hS (Space.representedSpace T₀).1 (Space.representedSpace
          T₀).2 T)) ∧
      (∀ T, ObjectProperty.IsTriangulated
        (CohomologySupportedOn B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 T)) ∧
      IsQuasiSeparatedSpace (Space.representedSpace T₀) ∧
      IsQuasiCompactSpace B S hS (⊤ : Subfunctor (Space.representedSpace T₀).1).toFunctor ∧
      IsAbsolutelyQuasiSeparated B S hS
        (⊤ : Subfunctor (Space.representedSpace T₀).1).toFunctor ∧
      IsClosed (∅ : Set (points B S hS (Space.representedSpace T₀).1)) ∧
      (∅ : Set (points B S hS (Space.representedSpace T₀).1)) ⊆
        (Set.range (pointsMap B S hS _ (⊤ : Subfunctor (Space.representedSpace T₀).1).ι))ᶜ := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  have hsq := (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top B S hS)
    (Space.representedSpace T₀).2 (isOpenSubspace_top (Space.representedSpace T₀).2)
  have e : (⊤ : Subfunctor (Space.representedSpace T₀).1).toFunctor ≅
    (Space.representedSpace T₀).1 :=
    asIso (⊤ : Subfunctor (Space.representedSpace T₀).1).ι
  refine ⟨hsq, isTriangulated_qcohDerived _, isTriangulated_qcohDerived _,
    isTriangulated_cohomologySupportedOn _, isTriangulated_cohomologySupportedOn _, hqs',
    IsQuasiCompactSpace.of_iso B S hS hqc e.symm, ?_, isClosed_empty, Set.empty_subset _⟩
  exact isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS
    hsq.isAlgebraicSpace hqs'
    (isQuasiSeparated_of_mono B S hS (⊤ : Subfunctor (Space.representedSpace T₀).1).ι
      inferInstance)

end

section

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

open DCAG.AlgebraicSpace DCAG.WeakApproximability.RecollementOfAdjoints

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of `exists_recollement_dqcZ_of_isOpenImmersion`**: at an affine `X = h_{T₀}` (for
instance the base `S` itself
when `S` is affine, e.g. `S = Spec ℤ`, `nonVacuity_base`), with `U = X`, `j = 𝟙_X`
and `W = |X|`, every hypothesis of `exists_recollement_dqcZ_of_isOpenImmersion` holds:
`X` quasi-compact and
quasi-separated, `j` a quasi-compact open immersion, `W` closed with quasi-compact (empty)
complement.  The lemma then gives the recollement `D_{qc}(X) → D_{qc}(X) → D_{qc,∅}(X)`. -/
theorem exists_recollement_dqcZ_of_isOpenImmersion_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      IsQuasiSeparatedSpace (Space.representedSpace T₀) ∧
      IsOpenImmersion B S hS
        (𝟙 (Space.representedSpace T₀) : Space.representedSpace T₀ ⟶
          Space.representedSpace T₀).hom ∧
      IsQuasiCompact B S hS
        (𝟙 (Space.representedSpace T₀) : Space.representedSpace T₀ ⟶
          Space.representedSpace T₀).hom ∧
      IsClosed (Set.univ : Set (points B S hS (Space.representedSpace T₀).1)) ∧
      _root_.IsCompact (Set.univ : Set (points B S hS (Space.representedSpace T₀).1))ᶜ := by
  obtain ⟨hqc, hqs', hcl, hco⟩ := nonVacuity_affine_univ T₀ hT₀
  exact ⟨hqc, hqs',
    isOpenImmersion_of_isIso B S hS _, isQuasiCompact_of_isIso B S hS (𝟙 _), hcl, hco⟩

end

section LocallySmall

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated
open _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability
open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology
attribute [local instance] isTriangulated_qcohDerived
attribute [local instance] isTriangulated_qcohDerived_represented
  isTriangulated_support_represented

/-- **Non-vacuity of `exists_hom_shift_eq_zero_of_recollement_dqcZ`**: for every quasi-compact
quasi-separated algebraic space `X`, the recollement of GL26 Lemma A.4
(`exists_recollement_dqcZ_of_isOpenImmersion`) along `𝟙 : X ⟶ X` with `W = |X|` has
closed supports, its outer
terms are weakly approximable (LP26 Corollary 1.2, `satisfiesWA_of_qcqs`), and its
middle
term `D_qc(X)` has a compact generator (GL26 Lemma A.9, `dqcZ_compactlyGenerated`).
Such `X`
exist: `exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity_affine`. -/
theorem exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X) :
    ∃ (T₁ T₂ : Set (points B S hS X.1))
      (_ : Recollement (DqcZ X T₁) (DqcZ X Set.univ) (DqcZ X T₂)),
      IsClosed T₁ ∧ IsClosed T₂ ∧
      IsWeaklyApproximable.{u} (DqcZ X T₁) ∧
      IsWeaklyApproximable.{u} (DqcZ X T₂) ∧
      ∃ G' : DqcZ X Set.univ, IsCompactObject.{u} G' ∧ IsZeroDetecting G' := by
  have := compactSpace_points_of_isQuasiCompactSpace B S hS X.2 hqc
  have hcl : IsClosed (Set.univ : Set (points B S hS X.1)) := isClosed_univ
  have hco : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  have hoi : IsOpenImmersion B S hS (𝟙 X : X ⟶ X).hom := isOpenImmersion_of_isIso B S hS (𝟙 X.1)
  have hjqc : IsQuasiCompact B S hS (𝟙 X : X ⟶ X).hom := isQuasiCompact_of_isIso B S hS (𝟙 X.1)
  obtain ⟨R, -⟩ := exists_recollement_dqcZ_of_isOpenImmersion hqc hqs (𝟙 X) hoi
      hjqc Set.univ hcl hco
  have hWA := satisfiesWA_of_qcqs X hqc hqs
  have hid : pointsMap B S hS X.1 (𝟙 X : X ⟶ X).hom = id := pointsMap_id B S hS X.1
  have h₁ : pointsMap B S hS X.1 (𝟙 X : X ⟶ X).hom ⁻¹' (Set.univ : Set (points B S hS X.1)) =
      Set.univ := Set.preimage_univ
  have h₂ : (Set.univ : Set (points B S hS X.1)) ∩
      (Set.range (pointsMap B S hS X.1 (𝟙 X : X ⟶ X).hom))ᶜ = ∅ := by
    rw [hid, Set.range_id, Set.compl_univ, Set.inter_empty]
  obtain ⟨-, ⟨G', -, hG'c, hG'g, -⟩, -⟩ := dqcZ_compactlyGenerated X hqc hqs
      Set.univ hcl hco
  refine ⟨_, _, R, ?_, ?_, hWA _ ?_ ?_, hWA _ ?_ ?_, G', hG'c, hG'g⟩
  · rw [h₁]; exact isClosed_univ
  · rw [h₂]; exact isClosed_empty
  · rw [h₁]; exact isClosed_univ
  · rw [h₁, Set.compl_univ]; exact isCompact_empty
  · rw [h₂]; exact isClosed_empty
  · rw [h₂, Set.compl_empty]; exact isCompact_univ

/-- **Non-vacuity, an instance**: at `X = h_{T₀}` with `T₀` affine (`hX`, satisfied by `rfl`),
`X` is quasi-compact and quasi-separated, so
`exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity` applies;
such `T₀` exist over `Spec ℤ` (`exists_bigFppfSite_isAffine_nonempty_terminalObj`). -/
theorem exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity_affine
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (X : AlgebraicSpaces B S hS) (hX : X = Space.representedSpace T₀) :
    ∃ (T₁ T₂ : Set (points B S hS X.1))
      (_ : Recollement (DqcZ X T₁) (DqcZ X Set.univ) (DqcZ X T₂)),
      IsClosed T₁ ∧ IsClosed T₂ ∧
      IsWeaklyApproximable.{u} (DqcZ X T₁) ∧
      IsWeaklyApproximable.{u} (DqcZ X T₂) ∧
      ∃ G' : DqcZ X Set.univ, IsCompactObject.{u} G' ∧ IsZeroDetecting G' := by
  obtain ⟨hqc, hqs, -, -⟩ :=
    nonVacuity_affine_univ T₀ hT₀
  rw [← hX] at hqc hqs
  exact exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity X hqc hqs

end LocallySmall

end DCAG.Examples
