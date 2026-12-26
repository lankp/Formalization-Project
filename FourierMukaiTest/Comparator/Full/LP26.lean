/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.Coherence
import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforwardQc
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparison
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint

/-!
# The solution of the third-tier comparator for [LP26]

Each statement of `Preprints/Full/LP26.lean`, proved from the library's tagged theorems: the
solution module of `comparator/Full/LP26.json`.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

namespace LP26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space
open FourierMukai FourierMukai.AlgebraicSpace
open FourierMukai.WeakApproximability

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000]
  AlgebraicGeometry.Space.derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift
  AlgebraicGeometry.Space.quasicoherentDerivedProperty_isTriangulated
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over
  DerivedCategory.instAdditiveShiftFunctorInt DerivedCategory.instPretriangulated

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Corollary 1.2**, by `FourierMukai.WeakApproximability.satisfiesWA_of_qcqs`,
`FourierMukai.WeakApproximability.isWeaklyApproximable_dqc_of_qcqs` and
`FourierMukai.WeakApproximability.isCoherent_dqcZ_of_isNoetherianSpace`. -/
theorem cor_weak_approx_spaces (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    (∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
        HasCoproducts.{u} (quasicoherentDerivedSupportedOn X T).FullSubcategory ∧
          IsWeaklyApproximable.{u}
            (quasicoherentDerivedSupportedOn X T).FullSubcategory) ∧
      (HasCoproducts.{u} (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) ∧
        IsWeaklyApproximable.{u}
          (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)) ∧
      (IsNoetherian B S hS hZ X.1 →
        ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
          FourierMukai.WeakApproximability.IsCoherent.{u}
            (quasicoherentDerivedSupportedOn X T).FullSubcategory) :=
  ⟨fun T hT hTc ↦ ⟨AlgebraicSpace.hasCoproducts X T hT, satisfiesWA_of_qcqs hZ X hXqc hXqs T hT
    hTc⟩,
    ⟨hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2,
      isWeaklyApproximable_dqc_of_qcqs hZ X hXqc hXqs⟩,
    fun hN T hT hTc ↦ isCoherent_dqcZ_of_isNoetherianSpace hZ X hN T hT hTc⟩

/-- **Remark 5.2**, by
`FourierMukai.WeakApproximability.hasInducedTStructure_quasicoherentDerivedSupportedOn`. -/
theorem remark_5_2 (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    ∃ t : Triangulated.TStructure (quasicoherentDerivedSupportedOn X T).FullSubcategory,
      (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧ ∀ n E, t.ge n E ↔ E.obj.obj.IsGE n :=
  ⟨standardTStructure X T,
    fun n E ↦ by rw [Triangulated.TStructure.le_iff_isLE, standardTStructure_isLE_iff],
    fun n E ↦ by rw [Triangulated.TStructure.ge_iff_isGE, standardTStructure_isGE_iff]⟩

/-- **Remark 5.4**, by `FourierMukai.WeakApproximability.satisfiesWA_of_satisfiesStandardWA`. -/
theorem remark_5_4 (X : AlgebraicSpaces B S hS) (h : SatisfiesStandardWA X) : SatisfiesWA X :=
  satisfiesWA_of_satisfiesStandardWA X h

/-- **Lemma 5.5**, by
`FourierMukai.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject`. -/
theorem lem_compact_ext_vanishing (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G ⟶ G⟦n⟧, f = 0 :=
  exists_hom_shift_eq_zero_of_isCompactObject hZ X hXqc hXqs G hG

/-- **Lemma 5.6**, by
`FourierMukai.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject_dqcZ`. -/
theorem lem_perf_vanishing (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G' : (quasicoherentDerivedSupportedOn X T).FullSubcategory) (hG' : IsCompactObject.{u} G') :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
  exists_hom_shift_eq_zero_of_isCompactObject_dqcZ hZ X hXqc hXqs T hT hTc G' hG'

/-- **Lemma 5.7**, by
`FourierMukai.WeakApproximability.preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion`. -/
theorem lem_qcqs_open_pushforward {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (hX : IsQuasiCompactSpace B S hS X.1) :
    ((∀ I : Type u, PreservesColimitsOfShape (Discrete I) (pushQc j hjqc hjqs)) ∧
        ∃ r : ℤ, 0 ≤ r ∧ ∀ E, E.obj.IsLE 0 → ((pushQc j hjqc hjqs).obj E).obj.IsLE r) ∧
      ∀ V : Set (points B S hS U.1), IsOpen V →
        ∃ R : (quasicoherentDerivedSupportedOn U Vᶜ).FullSubcategory ⥤
            (quasicoherentDerivedSupportedOn X
              (pointsMap B S hS U.1 j.hom '' V)ᶜ).FullSubcategory,
          Nonempty (R ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ pushQc j hjqc hjqs) ∧
            (∀ I : Type u, PreservesColimitsOfShape (Discrete I) R) ∧
            ∃ r : ℤ, 0 ≤ r ∧ ∀ E, E.obj.obj.IsLE 0 → (R.obj E).obj.obj.IsLE r :=
  have h := preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion j hj hjqc hX
  ⟨h.1, fun V hV ↦ ⟨pushQcSupported j hj hjqc V hV, ⟨Iso.refl _⟩, h.2 V hV⟩⟩

/-- **Proposition 5.8**, by
`FourierMukai.WeakApproximability.satisfiesWA_of_isElementaryDistinguishedSquare` and
`FourierMukai.WeakApproximability.satisfiesStandardWA_of_isElementaryDistinguishedSquare`. -/
theorem prop_A8 {X Y : AlgebraicSpaces B S hS} {U : Subfunctor X.1} (f : Y ⟶ X)
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) :
    (SatisfiesWA (edsOpen B S hS hsq) → SatisfiesWA Y → SatisfiesWA X) ∧
      (SatisfiesStandardWA (edsOpen B S hS hsq) → SatisfiesStandardWA Y →
        SatisfiesStandardWA X) :=
  ⟨satisfiesWA_of_isElementaryDistinguishedSquare hsq hZ hXqc hXqs hUqc hYqc hYqs,
    satisfiesStandardWA_of_isElementaryDistinguishedSquare hsq hZ hXqc hXqs hUqc hYqc hYqs⟩

-- the name repeats the label of the result, with `-` written `_`
set_option linter.style.nameCheck false in
/-- **Lemma 5.9**, by
`FourierMukai.WeakApproximability.minusC_iff_isPseudoCoherent_of_inPreferredClass` and
`FourierMukai.WeakApproximability.minusC_boundedC_iff_coherent_of_inPreferredClass`. -/
theorem lem_characterize_T__c (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (h : SatisfiesStandardWA X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (t : Triangulated.TStructure (quasicoherentDerivedSupportedOn X T).FullSubcategory)
    (ht : InPreferredClass.{u} t) :
    (∀ E, minusC t (fun D ↦ IsCompactObject.{u} D) E ↔
        (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj) ∧
      (IsNoetherian B S hS hZ X.1 → ∀ E,
        (minusC t (fun D ↦ IsCompactObject.{u} D) E ↔
          DerivedCategoryB.IsBoundedAbove E.obj.obj ∧ ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
            ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
              E.obj.obj)) ∧
        (boundedC t (fun D ↦ IsCompactObject.{u} D) E ↔
          DerivedCategoryB.IsBounded E.obj.obj ∧ ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
            ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
              E.obj.obj))) :=
  ⟨minusC_iff_isPseudoCoherent_of_inPreferredClass X T hZ hXqc hXqs h hT hTc t ht,
    fun hN ↦ minusC_boundedC_iff_coherent_of_inPreferredClass X T hZ hN h hT hTc t ht⟩

end LP26
