/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward
import FourierMukai.AlgebraicSpace.DqcFunctors

/-!
# LP26 Lemma 5.7 as printed: `Rj_* : D_qc(U) ⥤ D_qc(X)` and its restrictions

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), **Lemma 5.7**
(`lem:qcqs_open_pushforward`): for `j : U ⟶ X` a quasi-compact open immersion of algebraic
spaces with `X` quasi-compact, the functor `Rj_* : D_qc(U) ⥤ D_qc(X)` preserves small coproducts
and there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`; for every open `V ⊆ |U|` the same
holds for the restricted functor `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ V}(X)`.

## Main definitions

* `pushQcSupported`: the restriction `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)`.

## Main results

* `preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion`: **Lemma 5.7** as printed, for the
  functors between the full subcategories.

## Implementation notes

The proof is LP26's.  `Rj_*` lands in `D_qc(X)` by Stacks 08FA (`pushQc`) and preserves small
coproducts by Stacks 08FB, in AxiomMath's form for `D_QCoh`
(`AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward`); the bound is that
of `push_of_isOpenImmersion` (Lipman's Proposition 3.9.2 on an affine étale presentation).  For the
restriction, `D_{qc,|U| ∖ V}(U)` has the coproducts of `D_qc(U)` (Stacks 08F3 and the remark before
0AED, `AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`,
`AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn`; `|U| ∖ V` is
closed), `Rj_*` sends them to coproducts of `D_qc(X)`, and the inclusion of `D_{qc,|X| ∖ j(V)}(X)`
in `D_qc(X)`, being fully faithful, reflects them.  `|X| ∖ V` is `(j '' V)ᶜ`, the complement of the
image of `V` under the points map of `j`.

The `D(𝒪)` forms (`push_of_isOpenImmersion`, `push_of_isOpenImmersion_supported`) are variants.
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
  {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- The restriction `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)` of `pushQc` (LP26 Lemma 5.7),
for `j` a quasi-compact open immersion and `V ⊆ |U|` open: it lands in `D_{qc,|X| ∖ j(V)}(X)` by
`push_dqcSupported`. -/
def pushQcSupported (h08IR : Mates.Tag08IRInput B S hS)
    (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS)
    (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (V : Set (points B S hS U.1)) (hV : IsOpen V) :
    DqcZ U Vᶜ ⥤ DqcZ X (pointsMap B S hS U.1 j.hom '' V)ᶜ :=
  (quasicoherentDerivedSupportedOn X _).lift
    ((quasicoherentDerivedSupportedOn U Vᶜ).ι ⋙
      pushQc j hjqc (isQuasiSeparated_of_isOpenImmersion j hj))
    fun E => (push_dqcSupported j h08IR hTorFlat hTorSymm hj hjqc V hV
      ⟨E.obj.property, E.property⟩).2

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`).  Let `j : U ⟶ X` be a quasi-compact open
immersion of algebraic spaces with `X` quasi-compact.  Then

1. `Rj_* : D_qc(U) ⥤ D_qc(X)` (`pushQc`) preserves small (`Type u`-indexed) coproducts;
2. there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`;
3. for every open `V ⊆ |U|`, the same statements hold for the restricted functor
   `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)` (`pushQcSupported`).

As in LP26: 1 is Stacks 08FB
(`AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward`), 2 is
`push_of_isOpenImmersion` (Lipman's Proposition 3.9.2 on an affine étale presentation of `X`), and 3
follows, the coproducts of `D_{qc,|U| ∖ V}(U)` being those of `D_qc(U)` (Stacks 08F3, the remark
before 0AED). -/
@[paper LP26 "lem:qcqs_open_pushforward"]
theorem preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion
    (h08IR : Mates.Tag08IRInput B S hS) (hTorFlat : Mates.TorIndependentOfFlatInput B S hS)
    (hTorSymm : Mates.TorIndependentSymmInput B S hS)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hX : IsQuasiCompactSpace B S hS X.1) :
    ((∀ I : Type u, PreservesColimitsOfShape (Discrete I)
        (pushQc j hjqc (isQuasiSeparated_of_isOpenImmersion j hj))) ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : (Dqc U).FullSubcategory, E.obj.IsLE 0 →
        ((pushQc j hjqc (isQuasiSeparated_of_isOpenImmersion j hj)).obj E).obj.IsLE r) ∧
    ∀ (V : Set (points B S hS U.1)) (hV : IsOpen V),
      (∀ I : Type u, PreservesColimitsOfShape (Discrete I)
        (pushQcSupported j h08IR hTorFlat hTorSymm hj hjqc V hV)) ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : DqcZ U Vᶜ, E.obj.obj.IsLE 0 →
        ((pushQcSupported j h08IR hTorFlat hTorSymm hj hjqc V hV).obj
          E).obj.obj.IsLE r := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  obtain ⟨-, -, ⟨r, hr, hb⟩, -⟩ :=
    push_of_isOpenImmersion h08IR hTorFlat hTorSymm j
      hj hjqc hX
  have hcop : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) (pushQc j hjqc hjqs) :=
    fun I => AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward B S hS j
      hjqc
      hjqs I
  refine ⟨⟨hcop, r, hr, fun E h0 => hb E.obj E.property h0⟩, fun V hV => ⟨fun I => ?_,
    r, hr, fun E h0 => hb E.obj.obj E.obj.property h0⟩⟩
  have := (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS)
    U.1 U.2
  have := AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn U Vᶜ
    hV.isClosed_compl I
  have h₁ : PreservesColimitsOfShape (Discrete I) (quasicoherentDerivedSupportedOn U Vᶜ).ι :=
    inferInstance
  have h₂ : PreservesColimitsOfShape (Discrete I)
      ((quasicoherentDerivedSupportedOn U Vᶜ).ι ⋙ pushQc j hjqc hjqs) :=
    @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁ (hcop I)
  have : PreservesColimitsOfShape (Discrete I)
      (pushQcSupported j h08IR hTorFlat hTorSymm hj hjqc V hV ⋙
        (quasicoherentDerivedSupportedOn X _).ι) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (ObjectProperty.liftCompιIso
        (quasicoherentDerivedSupportedOn X (pointsMap B S hS U.1 j.hom '' V)ᶜ)
        ((quasicoherentDerivedSupportedOn U Vᶜ).ι ⋙ pushQc j hjqc hjqs) _).symm h₂
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (quasicoherentDerivedSupportedOn X _).ι

end RelativeFM.Spaces.LP26
