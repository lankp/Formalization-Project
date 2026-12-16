/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.HomVanishing
import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward

/-!
# Non-vacuity of LP26 Lemmas 5.5 and 5.7 over algebraic spaces

CLAUDE.md, verification step 5: the hypotheses of `exists_hom_obj_shift_eq_zero_of_isCompactObject`
and `push_of_isOpenImmersion` (`FourierMukai/WeakApproximability/AlgebraicSpace/HomVanishing.lean`,
`FourierMukai/WeakApproximability/AlgebraicSpace/OpenPushforward.lean`) are satisfiable.  The
witness is an affine object `T₀` of the big fppf site (for instance the identity of an affine base
`S`, e.g. `S = Spec ℤ`, see `Supported.nonVacuity_base` and `Supported.isAffine_terminal`) and the
algebraic space `h_{T₀}` it represents, which is quasi-compact and quasi-separated
(`Supported.nonVacuity_affine_univ`):

* `exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity`: `D_qc(h_{T₀})` has a compact object
  (a perfect generator of `D_{qc,|X|}(X) = D_qc(X)`, Stacks 0AEC, compact by 09M8), and Lemma 5.5
  applies to it;
* `isTriangulated_qcohDerived_and_cohomologySupportedOn`: the instance arguments of Lemma 5.6 hold
  for every `X` (the non-vacuity of Lemma 5.6 itself is
  `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity`,
  `FourierMukai/WeakApproximability/AlgebraicSpace/PerfVanishing.lean`);
* `push_of_isOpenImmersion_nonVacuity`: the identity of `h_{T₀}` is a quasi-compact open immersion
  into a quasi-compact space, so Lemma 5.7 applies (for every open `V`).

The inputs are tagged AxiomMath theorems
(`FourierMukai/AlgebraicSpace/Supported/Basic.lean`, `FourierMukai/BaseChange/Inputs.lean`,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`).

## Main results

* `RelativeFM.Spaces.LP26.exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity`: Non-vacuity
  of Lemma 5.5: on the affine space `X = h_{T₀}` (quasi-compact and quasi-separated), `D_qc(X)` has
  a compact object `G`.
* `RelativeFM.Spaces.LP26.push_of_isOpenImmersion_nonVacuity`: Non-vacuity of Lemma 5.7: the
  identity of the affine space `X = h_{T₀}` is a quasi-compact open immersion into a quasi-compact
  space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.LP26

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 5.5**: on the affine space `X = h_{T₀}` (quasi-compact and
quasi-separated), `D_qc(X)` has a compact object `G`, and
`exists_hom_obj_shift_eq_zero_of_isCompactObject` gives `Hom(G, G[n]) = 0` for `n ≫ 0`. -/
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS B.contains_terminal (Supported.representedSpace T₀).1 ∧
      ∃ G : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Supported.representedSpace T₀).1
          (Supported.representedSpace T₀).2,
        IsCompactObject.{u} G ∧
          ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G.obj ⟶ G.obj⟦n⟧, f = 0 := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ B.contains_terminal T₀ hT₀
  obtain ⟨-, P, hP, -⟩ :=
    dqcZ_compactlyGenerated_nonVacuity T₀ hT₀
  have hG := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect _ hqc hqs' P.obj).2 hP
  exact ⟨hqc, hqs', P.obj, hG, exists_hom_obj_shift_eq_zero_of_isCompactObject
    B.contains_terminal _ hqc hqs' P.obj hG⟩

/-- The instance arguments of `exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ` and
`exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity` hold for every `X` and `T`, from
Stacks 06UQ and `AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`. -/
theorem isTriangulated_qcohDerived_and_cohomologySupportedOn
    (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) :
    (qcohDerived X).IsTriangulated ∧
      ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T) :=
  ⟨isTriangulated_qcohDerived _, isTriangulated_support _ _⟩

/-- **Non-vacuity of Lemma 5.7**: the identity of the affine space `X = h_{T₀}` is a quasi-compact
open immersion into a quasi-compact space, so `push_of_isOpenImmersion` applies to it. -/
theorem push_of_isOpenImmersion_nonVacuity
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS)
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ j : Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀,
      IsOpenImmersion B S hS j.hom ∧ IsQuasiCompact B S hS j.hom ∧
      IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1 ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS (Supported.representedSpace T₀), Dqc _ E → E.IsLE 0 →
        ((push j).obj E).IsLE r := by
  let j : Supported.representedSpace T₀ ⟶ Supported.representedSpace T₀ := 𝟙 _
  have hj : IsOpenImmersion B S hS j.hom := isOpenImmersion_id (Supported.representedSpace T₀)
  have hjqc : IsQuasiCompact B S hS j.hom := isQuasiCompact_of_isIso' (𝟙 (Supported.representedSpace
    T₀).1)
  have hX := isQuasiCompact_yoneda_of_compact B S hS T₀ inferInstance
  exact ⟨j, hj, hjqc, hX,
    (push_of_isOpenImmersion h08IR hTorFlat hTorSymm j
      hj hjqc hX).2.2.1⟩

end RelativeFM.Spaces.LP26
