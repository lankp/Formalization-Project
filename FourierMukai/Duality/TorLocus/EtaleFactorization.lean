/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
import FourierMukai.AlgebraicSpace.Points.QuasiAffine
import FourierMukai.Duality.BaseChangeDirectImage
import FourierMukai.Duality.TorLocus.FlatDirectImage
import FourierMukai.Duality.TorLocus.ProjectiveFactorizationKernel
import FourierMukai.ForMathlib.CategoryTheory.Limits.PullbackCube

/-!
# The base change map of `(-)^×` when an étale base change has a projective factorization

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `v : Y ⟶ Z` flat and
`g : X ⟶ Z` proper, let `r : U ⟶ W` be an open subspace on which `f : W ⟶ Y` has finite
Tor-dimension, and let `θ : T ⟶ Z` be an étale morphism such that the base change of `g` to `T` is
the composite of a closed immersion `j : X₁ ⟶ P` and a smooth proper morphism `q : P ⟶ T`, such as
the projection of a projective bundle.  Then the conclusions of [Nee23, Lemma 6.5] hold on the
direct images `Rθ_* M`: this is [Nee23, Lemma 6.7].

## Main results

* `isIso_pullQc_map_upperTimesBaseChange_app_pushQc`: `Lr^*` of the base change map
  `Lu^*g^×Rθ_*M ⟶ f^×Lv^*Rθ_*M` is an isomorphism;
* `preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc_comp_pullQc`: `Lr^*Lu^*g^×Rθ_*` respects
  coproducts;
* `isZero_pullQc_pullQc_upperTimes_pushQc_iff`: for `P = ℙⁿ_T` over an affine scheme `T`,
  `Lr^*Lu^*g^×Rθ_*M` is zero if and only if `Lr^*Lu^*Lg^*Rθ_*M` is.

## Implementation notes

The square is pulled back to `T` (`exists_isPullback_cube_of_isEtale`), where [Nee23, Lemma 6.5]
applies.  The functors over `Z` and over `T` are compared by flat base change for direct images
(`pushQcPullQcIso`, [Stacks, Tag 08IR]) and for `(-)^×` (`pushQcUpperTimesIso`), the base change
maps by `isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom`.

## References

* [Nee23, Notation 6.4, Lemma 6.7]
* [Stacks, Tag 08IR]

## Tags

Grothendieck duality, base change, coproducts, étale morphism, projective morphism
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace


attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {U W X Y Z T X₁ P : AlgebraicSpaces B S hS}
  {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} {r : U ⟶ W} {θ : T ⟶ Z} {θX : X₁ ⟶ X}
  {j : X₁ ⟶ P} {q : P ⟶ T}

section Cube

variable {U₁ W₁ Q Y₁ : AlgebraicSpaces B S hS} {r₁ : U₁ ⟶ W₁} {u₁ : W₁ ⟶ X₁} {i : W₁ ⟶ Q}
  {w : Q ⟶ P} {p : Q ⟶ Y₁} {v₁ : Y₁ ⟶ T} {θY : Y₁ ⟶ Y} {θW : W₁ ⟶ W} {θU : U₁ ⟶ U}

/-- An étale base change `Y₁ = T ×_Z Y` of a Noetherian algebraic space `Y` along `T ⟶ Z`, with `T`
Noetherian and `Z` quasi-separated, is Noetherian. -/
theorem isNoetherian_of_isPullback_of_isEtale (sqv : IsPullback v₁ θY θ v)
    (hθ : Space.IsEtale B S hS θ.hom) (hTN : Space.IsNoetherian B S hS hZ T.1)
    (hZN : Space.IsNoetherian B S hS hZ Z.1) (hYN : Space.IsNoetherian B S hS hZ Y.1) :
    Space.IsNoetherian B S hS hZ Y₁.1 :=
  ⟨isQuasiCompactSpace_of_isPullback hZ sqv hTN.1 hZN.2.1 hYN.1,
    isAbsolutelyQuasiSeparated_of_isPullback hZ sqv hTN.2.1 hYN.2.1,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS Y₁.2 Y.2 θY.hom
      (isLocallyOfFiniteType_of_isEtale' B S hS θY.hom
        (isEtale_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS
          sqv.flip) Y₁.2 Y.2 T.2 Z.2 hθ)) hYN.2.2⟩

/-- Finite Tor-dimension of a morphism locally of finite type to a Noetherian algebraic space is
stable under flat base change: such a morphism has finite Tor-dimension if and only if it is
perfect ([Stacks, Tag 0687], [Stacks, Tag 069C]). -/
theorem hasFiniteTorDimension_of_isPullback_of_isFlat {U₁ U Y₁ Y : AlgebraicSpaces B S hS}
    {θU : U₁ ⟶ U} {k₁ : U₁ ⟶ Y₁} {k : U ⟶ Y} {θY : Y₁ ⟶ Y} (sq : IsPullback θU k₁ k θY)
    (hθY : Space.IsFlat B S hS θY.hom) (hYN : Space.IsNoetherian B S hS hZ Y.1)
    (hkf : Space.IsLocallyOfFiniteType B S hS k.hom) (hk : HasFiniteTorDimension k) :
    HasFiniteTorDimension k₁ :=
  hasFiniteTorDimension_of_isPerfect k₁ (isPerfect_of_isPullback_of_isFlat B S hS inferInstance
    sq hθY (isPerfect_of_hasFiniteTorDimension hZ k hYN hkf hk))

/-- **The diagram of the proof of [Nee23, Lemma 6.7]**: the base change of the square
`W = X ×_Z Y` and of the open immersion `r : U ⟶ W` along an étale morphism `θ : T ⟶ Z` of
Noetherian algebraic spaces.  The base change `j ≫ q : X₁ ⟶ T` of `g` and its factorization are
pulled back to `Y₁ = Y ×_Z T`; the spaces of the diagram are quasi-compact and quasi-separated, and
the base change `r₁ ≫ i ≫ p : U₁ ⟶ Y₁` of `r ≫ f` has finite Tor-dimension. -/
theorem exists_isPullback_cube_of_isEtale (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
    (sqθ : IsPullback θX (j ≫ q) g θ) (hgp : Space.IsProper B S hS g.hom)
    (hθ : Space.IsEtale B S hS θ.hom) (hTN : Space.IsNoetherian B S hS hZ T.1)
    (hZN : Space.IsNoetherian B S hS hZ Z.1) (hYN : Space.IsNoetherian B S hS hZ Y.1)
    (hvf : Space.IsFlat B S hS v.hom) (hr : Space.IsOpenImmersion B S hS r.hom)
    (hrf : HasFiniteTorDimension (r ≫ f)) :
    ∃ (U₁ W₁ Q Y₁ : AlgebraicSpaces B S hS) (r₁ : U₁ ⟶ W₁) (u₁ : W₁ ⟶ X₁) (i : W₁ ⟶ Q)
      (w : Q ⟶ P) (p : Q ⟶ Y₁) (v₁ : Y₁ ⟶ T) (θY : Y₁ ⟶ Y) (θW : W₁ ⟶ W) (θU : U₁ ⟶ U),
      (IsPullback u₁ i j w ∧ IsPullback w p q v₁ ∧ IsPullback v₁ θY θ v ∧
        IsPullback θW (i ≫ p) f θY ∧ IsPullback u₁ θW θX u ∧ IsPullback θU r₁ r θW) ∧
      (Space.IsNoetherian B S hS hZ Y₁.1 ∧ Space.IsNoetherian B S hS hZ W.1 ∧
        IsQcqsHom hZ (j ≫ q) ∧ IsQcqsHom hZ θX ∧ IsQcqsHom hZ θW ∧ IsQcqsHom hZ θU) ∧
      Space.IsFlat B S hS v₁.hom ∧ Space.IsFlat B S hS θY.hom ∧
        Space.IsOpenImmersion B S hS r₁.hom ∧ HasFiniteTorDimension (r₁ ≫ i ≫ p) := by
  obtain ⟨U₁, W₁, Q, Y₁, r₁, u₁, i, w, p, v₁, θY, θW, θU, sqt, sqb, sqv, sqf, squ, sqU⟩ :=
    IsPullback.exists_cube r sq sqθ
  have hY₁N := isNoetherian_of_isPullback_of_isEtale sqv hθ hTN hZN hYN
  have hfp : Space.IsProper B S hS f.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := isNoetherian_of_isProper' hZ f hYN hfp
  have hW₁N := isNoetherian_of_isProper' hZ (i ≫ p) hY₁N
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sqf hfp)
  have hX₁N := isNoetherian_of_isProper' hZ (j ≫ q) hTN
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sqθ hgp)
  have hθY : Space.IsFlat B S hS θY.hom :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sqv (isFlat_of_isEtale B S hS hθ)
  have hUqc := isQuasiCompactSpace_of_isImmersion_of_isNoetherian B S hS hZ W.2 U.2 hWN r.hom
    (isImmersion_of_isOpenImmersion B S hS hr)
  have hUN := isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace B S hS hZ U.2 W.2 r.hom hr
    hUqc hWN
  have hrft : IsLocallyOfFiniteType B S hS (r ≫ f).hom :=
    isLocallyOfFiniteType_comp B S hS U.2 W.2 Y.2 r.hom f.hom
      (isLocallyOfFiniteType_of_isEtale' B S hS r.hom (isEtale_of_isOpenImmersion B S hS hr))
      hfp.2.1.1
  exact ⟨U₁, W₁, Q, Y₁, r₁, u₁, i, w, p, v₁, θY, θW, θU, ⟨sqt, sqb, sqv, sqf, squ, sqU⟩,
    ⟨hY₁N, hWN, isQcqsHom_of_qcqs hZ _ hX₁N.1 hX₁N.2.1 hTN.2.1,
      isQcqsHom_of_qcqs hZ _ hX₁N.1 hX₁N.2.1 hg.srcQs,
      isQcqsHom_of_qcqs hZ _ hW₁N.1 hW₁N.2.1 hWN.2.1,
      isQcqsHom_of_qcqs hZ _ (isQuasiCompactSpace_of_isPullback hZ sqU hUN.1 hWN.2.1 hW₁N.1)
        (isAbsolutelyQuasiSeparated_of_isPullback hZ sqU hUN.2.1 hW₁N.2.1) hUN.2.1⟩,
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sqv.flip hvf, hθY,
    isOpenImmersion_of_isPullback B S hS sqU hr,
    hasFiniteTorDimension_of_isPullback_of_isFlat (sqU.paste_vert sqf) hθY hYN hrft hrf⟩

/-- If `G` and `G₁` commute with the direct images along `θ` and `θX`, so do their composites with
the inverse images to `U` and to `U₁`. -/
def pushQcCompPullQcPullQcIso {G : (AlgebraicSpace.Dqc Z).FullSubcategory ⥤
    (AlgebraicSpace.Dqc X).FullSubcategory}
    {G₁ : (AlgebraicSpace.Dqc T).FullSubcategory ⥤ (AlgebraicSpace.Dqc X₁).FullSubcategory}
    (hθq : IsQcqsHom hZ θ) (hθX : IsQcqsHom hZ θX) (hθW : IsQcqsHom hZ θW) (hθU : IsQcqsHom hZ θU)
    (e : pushQc θ hθq.qc hθq.qs ⋙ G ≅ G₁ ⋙ pushQc θX hθX.qc hθX.qs)
    (squ : IsPullback u₁ θW θX u) (sqU : IsPullback θU r₁ r θW)
    (hu : Space.IsFlat B S hS u.hom) (hr : Space.IsFlat B S hS r.hom) :
    ((G₁ ⋙ pullQc u₁) ⋙ pullQc r₁) ⋙ pushQc θU hθU.qc hθU.qs ≅
      pushQc θ hθq.qc hθq.qs ⋙ (G ⋙ pullQc u) ⋙ pullQc r :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (pushQcPullQcIso sqU.flip hθW.qc hθW.qs hθU.qc hθU.qs hr).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (pushQcPullQcIso squ hθX.qc hθX.qs hθW.qc hθW.qs hu).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
      Functor.associator _ _ _) _ ≪≫
    Functor.associator _ _ _

/-- For a quasi-affine morphism `k`, the direct image `Rk_*` detects zero objects of `D_qc`
([GL26, Lemma 3.2]). -/
theorem isZero_pushQc_obj_iff_of_isQuasiAffineHom {V V' : AlgebraicSpaces B S hS} (k : V ⟶ V')
    (hk : IsQcqsHom hZ k) (hka : AlgebraicSpace.IsQuasiAffineHom k)
    (N : (AlgebraicSpace.Dqc V).FullSubcategory) :
    IsZero ((pushQc k hk.qc hk.qs).obj N) ↔ IsZero N := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
    (isZero_push_obj k ((ObjectProperty.ι _).map_isZero h))⟩
  have h' : IsZero ((push k).obj N.obj) := (ObjectProperty.ι _).map_isZero h
  exact IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) N
    (AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom hZ k hka hk.srcQc hk.srcQs hk.tgtQs _
      N.property h')

end Cube

variable (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hgp : Space.IsProper B S hS g.hom)
  (hZN : Space.IsNoetherian B S hS hZ Z.1) (hYN : Space.IsNoetherian B S hS hZ Y.1)
  (hvf : Space.IsFlat B S hS v.hom) (hr : Space.IsOpenImmersion B S hS r.hom)
  (hrf : HasFiniteTorDimension (r ≫ f)) (hTN : Space.IsNoetherian B S hS hZ T.1)
  (hθ : Space.IsEtale B S hS θ.hom) (hθq : IsQcqsHom hZ θ) (sqθ : IsPullback θX (j ≫ q) g θ)
  (hj : Space.IsClosedImmersion B S hS j.hom) (hqp : Space.IsProper B S hS q.hom)
  (hqs : Space.IsSmooth B S hS q.hom)

include sq hgp hZN hYN hvf hr hrf hTN hθ sqθ hj hqp hqs

/-- **Lemma 6.7** (i), for Noetherian algebraic spaces: let `W = X ×_Z Y` be a cartesian square with
`v : Y ⟶ Z` flat and `g : X ⟶ Z` proper, let `r : U ⟶ W` be an open subspace on which `f : W ⟶ Y`
has finite Tor-dimension, and let `θ : T ⟶ Z` be étale such that the base change `X₁ ⟶ T` of `g` is
the composite of a closed immersion `j : X₁ ⟶ P` and a smooth proper morphism `q : P ⟶ T`.  Then
`Lr^*` of the base change map `Lu^*g^×Rθ_*M ⟶ f^×Lv^*Rθ_*M` is an isomorphism for every
`M ∈ D_qc(T)`.

Source statement: With the conventions of Notation 6.4, assume further that the stack `\bar Z` in
the given étale map `θ_Z : \bar Z ⟶ Z` satisfies the resolution property.  Then the conclusions of
Notation 6.4 (i) and (ii) are true.

The conclusion (i) is that `u'^*Φ : u'^*u^*g^×θ_* ⟶ u'^*f^×v^*θ_*` is an isomorphism, for the open
immersion `u' : U ⟶ W` of the set `U` on which `f` has finite Tor-dimension.  The resolution
property provides the factorization with `P` the projective bundle of a vector bundle, whose
projection is smooth and proper; `r` may be `u'`. -/
@[paper Nee23 "6.7" "(i)"]
theorem isIso_pullQc_map_upperTimesBaseChange_app_pushQc
    (M : (AlgebraicSpace.Dqc T).FullSubcategory) :
    IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app
      ((pushQc θ hθq.qc hθq.qs).obj M))) := by
  obtain ⟨U₁, W₁, Q, Y₁, r₁, u₁, i, w, p, v₁, θY, θW, θU, ⟨sqt, sqb, sqv, sqf, squ, sqU⟩,
    ⟨hY₁N, hWN, hjq, -, hθW, hθU⟩, hv₁, hθY, hr₁, hrf₁⟩ :=
    exists_isPullback_cube_of_isEtale sq hg sqθ hgp hθ hTN hZN hYN hvf hr hrf
  have h₁ := isIso_pullQc_map_upperTimesBaseChange_app_of_isSmooth hZ sqt sqb hjq hj hqp hqs hTN
    hY₁N hv₁ hr₁ hrf₁ M
  refine (isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom (pullQc r) sq
    (sqt.paste_vert sqb) sqθ sqf sqv squ ⟨hWN.1, hWN.2.1⟩ ⟨hYN.1, hYN.2.1⟩ ⟨hZN.1, hZN.2.1⟩
    ⟨hY₁N.1, hY₁N.2.1⟩ hg hjq hθq hθW hvf hv₁
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hvf)
    (isFlat_of_isEtale B S hS hθ) hθY M).2 ?_
  exact (NatIso.isIso_map_iff (pushQcPullQcIso sqU.flip hθW.qc hθW.qs hθU.qc hθU.qs
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hr))) _).2
      ((pushQc θU hθU.qc hθU.qs).map_isIso _)

/-- **Lemma 6.7** (ii), for Noetherian algebraic spaces: in the situation of (i), the functor
`Lr^*Lu^*g^×Rθ_* : D_qc(T) ⥤ D_qc(U)` respects coproducts.

Source statement: With the conventions of Notation 6.4, assume further that the stack `\bar Z` in
the given étale map `θ_Z : \bar Z ⟶ Z` satisfies the resolution property.  Then the conclusions of
Notation 6.4 (i) and (ii) are true.

The conclusion (ii) is that the functors `u'^*u^*g^×θ_* ≅ u'^*f^×v^*θ_*`, isomorphic by (i), respect
coproducts. -/
@[paper Nee23 "6.7" "(ii)"]
theorem preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc_comp_pullQc (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (pushQc θ hθq.qc hθq.qs ⋙ (upperTimes g hg ⋙ pullQc u) ⋙ pullQc r) := by
  obtain ⟨U₁, W₁, Q, Y₁, r₁, u₁, i, w, p, v₁, θY, θW, θU, ⟨sqt, sqb, -, -, squ, sqU⟩,
    ⟨hY₁N, -, hjq, hθX, hθW, hθU⟩, hv₁, -, hr₁, hrf₁⟩ :=
    exists_isPullback_cube_of_isEtale sq hg sqθ hgp hθ hTN hZN hYN hvf hr hrf
  have := preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isSmooth hZ sqt sqb hjq hj hqp
    hqs hTN hY₁N hv₁ hr₁ hrf₁ J
  have : PreservesColimitsOfShape (Discrete J) (pushQc θU hθU.qc hθU.qs) :=
    preservesCoproducts_quasicoherentDerivedPushforward B S hS θU hθU.qc hθU.qs J
  exact preservesColimitsOfShape_of_natIso (pushQcCompPullQcPullQcIso hθq hθX hθW hθU
    (pushQcUpperTimesIso sqθ hg hjq hθq.qc hθq.qs hθX.qc hθX.qs (isFlat_of_isEtale B S hS hθ))
    squ sqU
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hvf)
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hr)))

omit hqp hqs hj sqθ hTN hθ in
include sq hgp hZN hYN hvf hr hrf in
/-- **Lemma 6.7**, the statement (iii) of its proof, on the direct images `Rθ_*M`: in the situation
of Lemma 6.7 (i), with `P = ℙⁿ_T` over an affine scheme `T`, the object `Lr^*Lu^*g^×Rθ_*M` is zero
if and only if `Lr^*Lu^*Lg^*Rθ_*M` is.

Source statement: In the case where the stacks are all noetherian, if `z ∈ D_qc(\bar Z)` is an
object then `\bar u'^*\bar u^*\bar g^×z ≅ \bar u'^*\bar f^×\bar v^*z = 0` if and only if
`\bar u'^*\bar u^*\bar g^*z ≅ \bar u'^*\bar f^*\bar v^*z = 0`.

The printed statement is that of Lemma 6.5 (iii) for the square over `\bar Z = T`; the two sides are
its images under the direct image to `U`, which detects zero objects since `θ` is quasi-affine
([GL26, Lemma 2.19]). -/
@[paper Nee23 "6.7" "proof, (iii)"]
theorem isZero_pullQc_pullQc_upperTimes_pushQc_iff {n : ℕ} {T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {θ : representedSpace T ⟶ Z}
    (hθ : Space.IsEtale B S hS θ.hom) (hθq : IsQcqsHom hZ θ)
    {j : X₁ ⟶ representedSpace (projectiveSpaceSite n T)}
    (sqθ : IsPullback θX (j ≫ representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) g θ)
    (hj : Space.IsClosedImmersion B S hS j.hom)
    (M : (AlgebraicSpace.Dqc (representedSpace T)).FullSubcategory) :
    IsZero ((pullQc r).obj ((pullQc u).obj ((upperTimes g hg).obj
      ((pushQc θ hθq.qc hθq.qs).obj M)))) ↔
    IsZero ((pullQc r).obj ((pullQc u).obj ((pullQc g).obj
      ((pushQc θ hθq.qc hθq.qs).obj M)))) := by
  have hTN : Space.IsNoetherian B S hS hZ (representedSpace T).1 :=
    isNoetherian_of_isEtale_of_isAffineSpace B S hS hZ (representedSpace T).2 Z.2 θ.hom hθ
      ⟨T, inferInstance, ⟨Iso.refl _⟩⟩ hZN.2.2
  have hq := isSmooth_isProper_projectiveSpaceSiteHom n T
  set q := representedSpaceMap B S hS (projectiveSpaceSiteHom n T)
  obtain ⟨U₁, W₁, Q, Y₁, r₁, u₁, i, w, p, v₁, θY, θW, θU, ⟨sqt, sqb, -, -, squ, sqU⟩,
    ⟨hY₁N, -, hjq, hθX, hθW, hθU⟩, hv₁, -, hr₁, hrf₁⟩ :=
    exists_isPullback_cube_of_isEtale sq hg sqθ hgp hθ hTN hZN hYN hvf hr hrf
  have hθf := isFlat_of_isEtale B S hS hθ
  have huf := (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hvf
  have hrfl := isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hr)
  have hθUa : AlgebraicSpace.IsQuasiAffineHom θU :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sqU.flip)
      (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS squ)
        (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
          (AlgebraicSpaces.isPullback_hom B S hS sqθ.flip)
          (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hZ hZN.2.1 T inferInstance θ)))
  let e₁ := pushQcCompPullQcPullQcIso hθq hθX hθW hθU
    (pushQcUpperTimesIso sqθ hg hjq hθq.qc hθq.qs hθX.qc hθX.qs hθf) squ sqU huf hrfl
  let e₂ := pushQcCompPullQcPullQcIso hθq hθX hθW hθU
    (pushQcPullQcIsoOfIsFlat sqθ.flip hθq hθX hθf) squ sqU huf hrfl
  have h₁ := (e₁.app M).isZero_iff.symm.trans
    (isZero_pushQc_obj_iff_of_isQuasiAffineHom θU hθU hθUa _)
  have h₂ := (e₂.app M).isZero_iff.symm.trans
    (isZero_pushQc_obj_iff_of_isQuasiAffineHom θU hθU hθUa _)
  have h := isZero_pullQc_pullQc_upperTimes_iff_of_projectiveBundle hZ sqt sqb hjq hj hq.2 hq.1 hTN
    hY₁N hv₁ hr₁ hrf₁ (θ' := 𝟙 _) (θ := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp [q]⟩)
    (isEtale_of_isIso B S hS _)
    (fun x ↦ ⟨x, congrFun (pointsMap_id B S hS _) x⟩) hTN.2.1 M
  exact h₁.trans (h.trans h₂.symm)

end FourierMukai.Duality
