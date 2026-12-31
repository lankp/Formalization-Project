/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RepresentedZariskiDefiningIdeal
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.NonVacuity
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
public import TopicsForDerivedCategoriesInGeometry.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.Domination
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.FlatBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.FlatBoundedBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.Independence
public import TopicsForDerivedCategoriesInGeometry.Duality.Nagata
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.ProperRestriction
public import TopicsForDerivedCategoriesInGeometry.Duality.Rho
public import TopicsForDerivedCategoriesInGeometry.Duality.RhoComposite
public import TopicsForDerivedCategoriesInGeometry.Duality.RhoProper
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.Sigma
public import TopicsForDerivedCategoriesInGeometry.Duality.UnboundedRestriction
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.InternalHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.Compactification
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.EtaleLocality

/-!
# Non-vacuity of `library/TopicsForDerivedCategoriesInGeometry/Duality/`

The hypotheses of `isIso_chi_of_perf_of_isNoethSepFpHom`, `isIso_chi_and_isIso_sigma_of_perf` and
`isIso_upperTimesBaseChange_app_of_isAffine` (GL26 Lemmas 2.24, `lem:neeman189`, and 2.23,
`lem:neeman188`) are jointly satisfiable.  Over an affine, locally Noetherian base scheme `S` (e.g.
`Spec k`), with `X` the base space `h_S`:

* `isIso_chi_and_isIso_sigma_of_perf_nonVacuity`: `f = 𝟙_X` is a 1-morphism of
  `(Sp/S)_{Noeth,sep,fp}` with the
  trivial compactification `𝟙 = 𝟙 ∘ 𝟙`, and `E = G = 0` (the zero object is perfect); the
  conclusions of `isIso_chi_and_isIso_sigma_of_perf` hold;
* `upperTimesBaseChange_open_nonVacuity`: the square of identities of `h_S`, with `g = 𝟙` proper
  between Noetherian spaces, `v = 𝟙` a quasi-compact open immersion and `E = 0 ∈ D^+_qc`, satisfies
  every hypothesis of `isIso_upperTimesBaseChange_app_of_isOpenImmersion`;
* `upperTimesBaseChange_isIso_nonVacuity`: the same square satisfies every hypothesis of
  `isIso_upperTimesBaseChange_app_of_isPerfect_pull` (including its perfectness hypothesis) and of
  `isIso_upperTimesBaseChange_app_of_isIso` (`f = 𝟙` is an isomorphism);
* `compactificationHom_nonVacuity`: a compactification of `𝟙_{h_S}` with the identity morphism
  of compactifications (the hypothesis of `upperShriekIsoOfHom`);
* `upperShriek_independence_nonVacuity`: the hypotheses of `nonempty_upperShriek_iso` and
  `exists_dominating_compactification` (a compactification of `𝟙_{h_S}`, `h_S` Noetherian);
* `upperTimesBaseChange_etale_nonVacuity`: the hypotheses of
  `isIso_upperTimesBaseChange_app_of_isEtale` (`v = h(𝟙_S)` étale and quasi-affine);
* `upperTimesBaseChange_open_perfect_nonVacuity`: the hypotheses of
  `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect` (`v = 𝟙`, `f = 𝟙` perfect);
* `upperTimesBaseChange_etale_perfect_nonVacuity`: the hypotheses of
  `isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect` (`g = 𝟙_{h_S}` proper and perfect);
* `isIso_rho_app_of_dplusQc_nonVacuity`: a datum `RhoData (𝟙 h_S) (𝟙 h_S)` (trivial
  compactifications),
  with `ρ` invertible at `0 ∈ D^+_qc`;
* `isIso_rho_app_of_isProper_nonVacuity`: the same datum, with `g = 𝟙_{h_S}` proper; `ρ` is
  invertible
  at every `E ∈ D_qc` (`isIso_rho_app_of_isProper`);
* `isIso_rho_app_of_isProper_comp_nonVacuity`: the same datum, with `g ∘ f = 𝟙 ∘ 𝟙` proper; `ρ` is
  invertible at every `E ∈ D_qc` (`isIso_rho_app_of_isProper_comp`);
* `nagata_nonVacuity`: `𝟙_{h_S}` is separated and of finite type over the quasi-compact and
  quasi-separated `h_S`, the hypotheses of `nonempty_compactification` and `nonempty_rhoData`;
* `isIso_shriekBaseChange_app_nonVacuity`: the trivial compactification of `𝟙_{h_S}` with the
  squares of
  identities over `v = h(𝟙_S)` (étale, quasi-affine) and `v = 𝟙` (a quasi-compact open immersion)
  satisfies every hypothesis of `isIso_shriekBaseChange_app_of_isEtale` and
  `isIso_shriekBaseChange_app_of_isOpenImmersion` with
  `E = 0`;
* `isIso_upperTimesBaseChange_app_nonVacuity`: the square of identities over `v = h(𝟙_S)` (flat),
  with `g = 𝟙_X`
  proper, `X = h_S` Noetherian and affine, and `E = 0 ∈ D^+_qc`; the conclusion of
  `isIso_upperTimesBaseChange_app_of_isAffine` holds.

## Main definitions

* `baseObj`: The base object `S → S` of the big fppf site, whose represented space is the base
  space.

## Main results

* `isIso_chi_and_isIso_sigma_of_perf_nonVacuity`: Non-vacuity of Lemma 2.24 (`lem:neeman189`).
* `isIso_upperTimesBaseChange_app_nonVacuity`: Non-vacuity of Lemma 2.23, second part, affine case
  (`lem:neeman188`).
* `upperTimesBaseChange_open_nonVacuity`: Non-vacuity of the `D^+` open-immersion case of Lemma 2.23
  (`lem:neeman188`, second part, case (2)).
* `upperTimesBaseChange_open_perfect_nonVacuity`: Non-vacuity of Lemma 2.23, case (1), for a
  quasi-compact open immersion and `f` perfect (`lem:neeman188`).
* `upperTimesBaseChange_isIso_nonVacuity`: Non-vacuity of the unbounded open-immersion case of Lemma
  2.23 (`lem:neeman188`, second part, case (1)).
* `compactificationHom_nonVacuity`: Non-vacuity of `upperShriekIsoOfHom`.
* `upperShriek_independence_nonVacuity`: Non-vacuity of the independence of the compactification.
* `upperTimesBaseChange_etale_nonVacuity`: Non-vacuity of the étale case of Lemma 2.23
  (`lem:neeman188`, second part, case (2)).
* `upperTimesBaseChange_etale_perfect_nonVacuity`: Non-vacuity of Lemma 2.23, case (1), along an
  étale chart, for `g` perfect (`lem:neeman188`).
* `isIso_rho_app_of_dplusQc_nonVacuity`: Non-vacuity of Lemma 2.21, case (4) (`lem:neeman186`).
* `isIso_shriekBaseChange_app_nonVacuity`: Non-vacuity of the `f^!` form of Lemma 2.23, case (2)
  (`lem:neeman188`).
* `isIso_rho_app_of_isProper_nonVacuity`: Non-vacuity of Lemma 2.21, case (2) (`lem:neeman186`).
* `isIso_rho_app_of_isProper_comp_nonVacuity`: Non-vacuity of Lemma 2.21, case (3)
  (`lem:neeman186`).
* `nagata_nonVacuity`: Non-vacuity of Nagata's theorem for spaces (`nonempty_compactification`,
  `nonempty_rhoData`).

## References

* [GL26] Lemmas 2.19, 2.21, 2.23 and 2.24.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Non-vacuity of Lemma 2.24** (`lem:neeman189`): over an affine, locally Noetherian base `S`,
`f = 𝟙` on the base space is a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata compactification,
`E = 0` is perfect, and `χ(f,0,0)`, `σ(f,0,0)` are isomorphisms. -/
theorem isIso_chi_and_isIso_sigma_of_perf_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (hf : IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))),
      AlgebraicSpace.Perf _ (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
        IsIso (chi (𝟙 _) hf.isQcqsHom (zeroQc _) (zeroQc _)) ∧
        IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 (zeroQc _) (zeroQc _)) := by
  obtain ⟨hf, -, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
  have h0 : AlgebraicSpace.Perf _ (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj := perf_of_isZero
    (isZero_zero _)
  exact ⟨hf, c, h0, isIso_chi_and_isIso_sigma_of_perf hf c _ _ h0⟩

/-- The base object `S → S` of the big fppf site, whose represented space is the base space. -/
abbrev baseObj : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))

instance [IsAffine S] : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
  inferInstanceAs (IsAffine S)

/-- **Non-vacuity of Lemma 2.23, second part, affine case** (`lem:neeman188`): over an affine,
locally Noetherian base `S`, the square of identities of `h_S` over `v = h(𝟙_S)` satisfies every
hypothesis of `isIso_upperTimesBaseChange_app_of_isAffine` with `E = 0`. -/
theorem isIso_upperTimesBaseChange_app_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hYqc : IsQuasiCompactSpace B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hYqs : IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B S hS))
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
        IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
        DerivedCategoryB.IsBoundedBelow (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hid : representedSpaceMap B S hS (𝟙 (baseObj B S hS)) =
    𝟙 (AlgebraicSpace.baseSpace B S hS) :=
    ObjectProperty.hom_ext _ (yoneda.map_id _)
  have sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
    (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) := by
    rw [hid]; exact IsPullback.of_id_fst
  have hf := isNoethSepFpHom_id hN
  have hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]; exact isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2
  have hp : IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    isProperHom_id _
  have hE : DerivedCategoryB.IsBoundedBelow (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _)
  exact ⟨sq, hf.isQcqsHom, hN.1, hN.2.1, hv, hp, hN, hE,
    isIso_upperTimesBaseChange_app_of_isAffine (𝟙 (baseObj B S hS)) sq hp hf.isQcqsHom hN hN.1
        hN.2.1 hv _ hE⟩

/-- **Non-vacuity of the `D^+` open-immersion case of Lemma 2.23** (`lem:neeman188`, second part,
case (2)): over an affine, locally Noetherian base `S`, the square of identities of `h_S` satisfies
every hypothesis of `isIso_upperTimesBaseChange_app_of_isOpenImmersion` with `E = 0`. -/
theorem upperTimesBaseChange_open_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hYqc : IsQuasiCompactSpace B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hYqs : IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B S hS))
      (hv : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧ IsNoetherian B S hS
        (AlgebraicSpace.baseSpace B S hS).1 ∧
        IsOpenImmersion B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
          hS ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
        IsQuasiCompact B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS
          ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
        DplusQc (AlgebraicSpace.baseSpace B S hS) (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
    (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) := IsPullback.of_id_fst
  have hf := isNoethSepFpHom_id hN
  have hv : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    AlgebraicSpace.baseSpace B S hS).hom :=
    isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2
  have hp : IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    isProperHom_id _
  have hoi : IsOpenImmersion B S hS
      (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom :=
    isOpenImmersion_of_isIso B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS).1)
  have hqc : IsQuasiCompact B S hS
      (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom :=
    hf.isQcqsHom.qc
  have hE : DplusQc (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    ⟨DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _), (zeroQc _).property⟩
  exact ⟨sq, hf.isQcqsHom, hN.1, hN.2.1, hv, hp, hN, hoi, hqc, hE,
    isIso_upperTimesBaseChange_app_of_isOpenImmersion sq hf.isQcqsHom hp hN hN hoi hqc hN.1
      hN.2.1 hv _ hE⟩

/-- **Non-vacuity of Lemma 2.23, case (1), for a quasi-compact open immersion and `f` perfect**
(`lem:neeman188`): over an affine, locally Noetherian base `S`, the square of identities of `h_S`
(`g = 𝟙` proper, `v = 𝟙` a quasi-compact open immersion, `f = 𝟙` perfect) satisfies every hypothesis
of `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect`, whose conclusion holds at every
`E ∈ D_qc(h_S)`. -/
theorem upperTimesBaseChange_open_perfect_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hv : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
        IsOpenImmersion B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
          hS ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
        IsQuasiCompact B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS
          ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
        Space.IsPerfect B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
          hS ⟶ _).hom ∧
        ∀ E : (AlgebraicSpace.Dqc (AlgebraicSpace.baseSpace B S hS)).FullSubcategory,
          IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app E) := by
  obtain ⟨sq, hg, -, -, hv, hp, hN, hoi, hqc, -, -⟩ :=
    upperTimesBaseChange_open_nonVacuity B S hS
  have hperf : Space.IsPerfect B S hS
    (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶ _).hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation _
      (isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2)
      (isLocallyOfFinitePresentation_id B S hS (AlgebraicSpace.baseSpace B S hS).2)
  exact ⟨sq, hg, hN, hv, hp, hoi, hqc, hperf, fun E ↦
    isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect sq hg hp hN hN hN hoi hqc hv
      hperf E⟩

/-- **Non-vacuity of the unbounded open-immersion case of Lemma 2.23** (`lem:neeman188`, second
part, case (1)): over an affine, locally Noetherian base `S`, the square of identities of `h_S`
satisfies every hypothesis of `isIso_upperTimesBaseChange_app_of_isPerfect_pull` (its perfectness
hypothesis included) and of `isIso_upperTimesBaseChange_app_of_isIso`. -/
theorem upperTimesBaseChange_isIso_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hYqc : IsQuasiCompactSpace B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hYqs : IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B S hS))
      (hv : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧ IsNoetherian B S hS
        (AlgebraicSpace.baseSpace B S hS).1 ∧
        IsOpenImmersion B S hS
          (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
            AlgebraicSpace.baseSpace B S hS).hom ∧
        IsQuasiCompact B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS
          ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
        IsIso (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
        (∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS (AlgebraicSpace.baseSpace B S hS).1
            (AlgebraicSpace.baseSpace B S hS).2, IsCompactObject.{u} c →
          AlgebraicSpace.Perf (AlgebraicSpace.baseSpace B S hS)
            ((pull (𝟙 (AlgebraicSpace.baseSpace B S hS))).obj
            ((pushQc (𝟙 (AlgebraicSpace.baseSpace B S hS)) hg.qc hg.qs).obj c).obj)) ∧
        IsIso ((upperTimesBaseChange sq hg hYqc hYqs hv).app (zeroQc _)) := by
  obtain ⟨sq, hg, hYqc, hYqs, hv, hp, hN, hoi, hqc, -, -⟩ :=
    upperTimesBaseChange_open_nonVacuity B S hS
  have hperf := isPerfect_pull_push_of_isIso sq hg hv (inferInstance : IsIso (𝟙 _))
  exact ⟨sq, hg, hYqc, hYqs, hv, hp, hN, hoi, hqc, inferInstance, hperf,
    isIso_upperTimesBaseChange_app_of_isIso sq hg hp hN hN hoi hqc hYqc hYqs hv inferInstance _⟩

/-- **Non-vacuity of `upperShriekIsoOfHom`**: over an affine, locally Noetherian base `S`, `𝟙_{h_S}`
has a compactification `c` (Noetherian target, quasi-compact and quasi-separated source) with a
morphism of compactifications `c ⟶ c` (the identity). -/
theorem compactificationHom_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
      ∃ c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS)), Nonempty
        (CompactificationHom c c) := by
  obtain ⟨hf, -, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
  refine ⟨hf.noetherian_target, c, ⟨{
    q := 𝟙 _
    isProper_q := isProperHom_id _
    comm_p := Category.id_comp _
    isPullback := IsPullback.of_id_snd }⟩⟩

/-- **Non-vacuity of the independence of the compactification**: over an affine, locally Noetherian
base `S`, `𝟙_{h_S}` is quasi-compact and has a compactification, and `h_S` is Noetherian (the
hypotheses of `nonempty_upperShriek_iso` and `exists_dominating_compactification`, with `c₁ = c₂`).
-/
theorem upperShriek_independence_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
      IsQuasiCompact B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom ∧
      Nonempty (Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))) := by
  obtain ⟨hf, -, hc⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
  exact ⟨hf.noetherian_target, hf.isQcqsHom.qc, hc⟩

/-- **Non-vacuity of the étale case of Lemma 2.23** (`lem:neeman188`, second part, case (2)): over
an affine, locally Noetherian base `S`, the square of identities of `h_S` over `v = h(𝟙_S)` (étale,
and quasi-affine by Lemma 2.19) satisfies every hypothesis of
`isIso_upperTimesBaseChange_app_of_isEtale` with `E = 0`. -/
theorem upperTimesBaseChange_etale_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
        IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
        AlgebraicSpace.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
        DplusQc (AlgebraicSpace.baseSpace B S hS) (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hid : representedSpaceMap B S hS (𝟙 (baseObj B S hS)) =
    𝟙 (AlgebraicSpace.baseSpace B S hS) :=
    ObjectProperty.hom_ext _ (yoneda.map_id _)
  have sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
    (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) := by
    rw [hid]; exact IsPullback.of_id_fst
  have hf := isNoethSepFpHom_id hN
  have hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]; exact isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2
  have hét : IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom := by
    rw [hid]
    exact isEtale_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _)
  have hqa : AlgebraicSpace.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) :=
    AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hN.2.1 (baseObj B S hS) inferInstance _
  have hp : IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    isProperHom_id _
  have hE : DplusQc (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    ⟨DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _), (zeroQc _).property⟩
  exact ⟨sq, hf.isQcqsHom, hN, hv, hp, hét, hqa, hE,
    isIso_upperTimesBaseChange_app_of_isEtale sq hf.isQcqsHom hp hN hN hN hét hqa hv _ hE⟩

/-- **Non-vacuity of Lemma 2.23, case (1), along an étale chart, for `g` perfect**
(`lem:neeman188`): over an affine, locally Noetherian base `S`, the square of identities of `h_S`
over `v = h(𝟙_S)` has `g = 𝟙_{h_S}` proper and perfect (flat and locally of finite presentation) and
`v` étale and quasi-affine, so it satisfies every hypothesis of
`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`, whose conclusion holds at every
`E ∈ D_qc(h_S)`. -/
theorem upperTimesBaseChange_etale_perfect_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧ Space.IsPerfect B S hS
        (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace
          B S hS ⟶ _).hom ∧
        IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
        AlgebraicSpace.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
        ∀ E : (AlgebraicSpace.Dqc (AlgebraicSpace.baseSpace B S hS)).FullSubcategory,
          IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app E) := by
  obtain ⟨sq, hg, hN, hv, hp, hét, hqa, -, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS
  have hperf : Space.IsPerfect B S hS
    (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶ _).hom :=
    isPerfect_of_isFlat_of_isLocallyOfFinitePresentation _
      (isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2)
      (isLocallyOfFinitePresentation_id B S hS (AlgebraicSpace.baseSpace B S hS).2)
  exact ⟨sq, hg, hN, hv, hp, hperf, hét, hqa, fun E ↦
    isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect sq hg hp hperf hN hN hN hét hqa hv E⟩

/-- **Non-vacuity of Lemma 2.21, case (4)** (`lem:neeman186`): over an affine, locally Noetherian
base `S`, `f = g = 𝟙_{h_S}` with the trivial compactifications is a datum for `ρ`, `h_S` is
Noetherian, and `ρ` is invertible at `0 ∈ D^+_qc`. -/
theorem isIso_rho_app_of_dplusQc_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (D : RhoData (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1),
      DplusQc (AlgebraicSpace.baseSpace B S hS) (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
        IsIso ((rho D hN hN).app (zeroQc _)) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hp : IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    isProperHom_id _
  let c := Compactification.ofProper (𝟙 (AlgebraicSpace.baseSpace B S hS)) hp
  have hc : 𝟙 (AlgebraicSpace.baseSpace B S hS) = c.p ≫ c.j := (Category.id_comp _).symm
  have hp' : IsProper B S hS (c.p ≫ c.j).hom := hc ▸ hp
  let D : RhoData (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    ⟨c, c, Compactification.ofProper _ hp'⟩
  have hE : DplusQc (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    ⟨DerivedCategoryB.isBoundedBelow_of_isZero (isZero_zero _), (zeroQc _).property⟩
  exact ⟨D, hN, hE, isIso_rho_app_of_dplusQc D hN hN _ hE⟩

/-- **Non-vacuity of the `f^!` form of Lemma 2.23, case (2)** (`lem:neeman188`): over an affine,
locally Noetherian base `S`, `f = 𝟙_{h_S}` with its trivial compactification and the squares of
identities over `v = h(𝟙_S)` (étale, quasi-affine) and over `v = 𝟙` (a quasi-compact open immersion)
satisfy every hypothesis of `isIso_shriekBaseChange_app_of_isEtale` and of
`isIso_shriekBaseChange_app_of_isOpenImmersion` with `E = 0`. -/
theorem isIso_shriekBaseChange_app_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1),
      (∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
          (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
        (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
        IsEtale B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom ∧
          AlgebraicSpace.IsQuasiAffineHom (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) ∧
          DplusQc (AlgebraicSpace.baseSpace B S hS) (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
          IsIso ((shriekBaseChange sq c hN hN hv).app (zeroQc _))) ∧
      (∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
          (𝟙 (AlgebraicSpace.baseSpace B S hS)))
        (hv : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
          AlgebraicSpace.baseSpace B S hS).hom),
        IsOpenImmersion B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
          hS ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
          IsQuasiCompact B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
            hS ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
          IsIso ((shriekBaseChange sq c hN hN hv).app (zeroQc _))) := by
  obtain ⟨sq, -, hN, hv, hp, hét, hqa, hE, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS
  obtain ⟨sq', -, -, -, hv', -, -, hoi, hqc, hE', -⟩ :=
    upperTimesBaseChange_open_nonVacuity B S hS
  let c := Compactification.ofProper (𝟙 (AlgebraicSpace.baseSpace B S hS)) hp
  exact ⟨c, hN, ⟨sq, hv, hét, hqa, hE, isIso_shriekBaseChange_app_of_isEtale sq c hN hN hv hét hqa _
      hE⟩,
    ⟨sq', hv', hoi, hqc, isIso_shriekBaseChange_app_of_isOpenImmersion sq' c hN hN hv' hoi hqc _
        hE'⟩⟩

/-- **Non-vacuity of Lemma 2.21, case (2)** (`lem:neeman186`): over an affine, locally Noetherian
base `S`, `f = g = 𝟙_{h_S}` with the trivial compactifications is a datum for `ρ` with `g` proper
and `h_S` Noetherian, and `ρ` is invertible at every `E ∈ D_qc`. -/
theorem isIso_rho_app_of_isProper_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (D : RhoData (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1),
      IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom ∧
        ∀ E : (AlgebraicSpace.Dqc (AlgebraicSpace.baseSpace B S hS)).FullSubcategory,
          IsIso ((rho D hN hN).app E) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hp : IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    isProperHom_id _
  let c := Compactification.ofProper (𝟙 (AlgebraicSpace.baseSpace B S hS)) hp
  have hc : 𝟙 (AlgebraicSpace.baseSpace B S hS) = c.p ≫ c.j := (Category.id_comp _).symm
  have hp' : IsProper B S hS (c.p ≫ c.j).hom := hc ▸ hp
  let D : RhoData (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS)) :=
    ⟨c, c, Compactification.ofProper _ hp'⟩
  exact ⟨D, hN, hp, fun E ↦ isIso_rho_app_of_isProper D hN hN hp E⟩

/-- **Non-vacuity of Lemma 2.21, case (3)** (`lem:neeman186`): over an affine, locally Noetherian
base `S`, `f = g = 𝟙_{h_S}` with the trivial compactifications is a datum for `ρ` with `g ∘ f`
proper and `h_S` Noetherian, and `ρ` is invertible at every `E ∈ D_qc`. -/
theorem isIso_rho_app_of_isProper_comp_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (D : RhoData (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1),
      IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) ≫ 𝟙 (AlgebraicSpace.baseSpace B S hS) :
        AlgebraicSpace.baseSpace B S hS ⟶ AlgebraicSpace.baseSpace B S hS).hom ∧
        ∀ E : (AlgebraicSpace.Dqc (AlgebraicSpace.baseSpace B S hS)).FullSubcategory,
          IsIso ((rho D hN hN).app E) := by
  obtain ⟨D, hN, hp, -⟩ := isIso_rho_app_of_isProper_nonVacuity B S hS
  have hp' : IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) ≫
    𝟙 (AlgebraicSpace.baseSpace B S hS) :
      AlgebraicSpace.baseSpace B S hS ⟶ AlgebraicSpace.baseSpace B S hS).hom := by
    rw [Category.id_comp]; exact hp
  exact ⟨D, hN, hp', fun E ↦ isIso_rho_app_of_isProper_comp D hN hN hp' E⟩

/-- **Non-vacuity of Nagata's theorem for spaces** (`nonempty_compactification`,
`nonempty_rhoData`): over an affine, locally Noetherian base `S`, `𝟙_{h_S}` is separated and of
finite type and `h_S` is quasi-compact and quasi-separated. -/
theorem nagata_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
      IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B S hS) ∧
      IsSeparated B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom ∧
      IsFiniteType B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom ∧
      Nonempty (RhoData (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS))) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hsep : IsSeparated B S hS
      (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom :=
    isSeparated_of_isIso B S hS _
  have hft : IsFiniteType B S hS
      (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        AlgebraicSpace.baseSpace B S hS).hom :=
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _ (isEtale_of_isIso B S hS _),
      isQuasiCompact_of_isIso B S hS _⟩
  exact ⟨hN.1, hN.2.1, hsep, hft,
    nonempty_rhoData _ _ hN.1 hN.2.1 hN.1 hN.2.1 hsep hft hsep hft⟩

/-- **Non-vacuity of Lemma 2.23, case (2), for a flat base change** (`lem:neeman188`): over an
affine, locally Noetherian base `S`, the square of identities of `h_S` over `v = h(𝟙_S)` (flat) has
`g = 𝟙_{h_S}` proper and `h_S` Noetherian, the zero object lies in `D^+_qc(h_S)`, and
`isIso_upperTimesBaseChange_app_of_isFlat` applies to it. -/
theorem upperTimesBaseChange_flat_nonVacuity (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      AlgebraicSpace.IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
        DplusQc (AlgebraicSpace.baseSpace B S hS) (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
        IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app (zeroQc _)) := by
  obtain ⟨sq, hg, hN, hv, hp, -, -, hE, -⟩ := upperTimesBaseChange_etale_nonVacuity B S hS
  exact ⟨sq, hg, hN, hv, hp, hE,
    isIso_upperTimesBaseChange_app_of_isFlat sq hg hp hN hN hN hv _ hE⟩

end DCAG.Examples
