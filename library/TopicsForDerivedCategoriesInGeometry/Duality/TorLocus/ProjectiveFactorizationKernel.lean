/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLeftIso
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ClosedImmersionSupport
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProjectiveFactorization
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProjectiveSpaceDuality
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProperFlatSupport

/-!
# The kernels of `u^*g^×` and `u^*g^*` on the locus of finite Tor-dimension

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `v : Y ⟶ Z` flat, in
which `g : X ⟶ Z` is the composite of a closed immersion `X ⟶ P` and the projection of a projective
bundle `P ⟶ Z`.  On the open subspace of `W` where the base change `f : W ⟶ Y` of `g` has finite
Tor-dimension, `u^*g^×z` vanishes if and only if `u^*g^*z` does.

## Main results

* `isZero_pullQc_upperTimes_iff_isZero_pullQc_pullQc`: the statement for `f`, over `Y`.
* `isZero_pullQc_pullQc_upperTimes_iff_of_projectiveBundle`: for `g` a closed immersion followed by
  a projective bundle, the pullbacks of `g^×z` and of `Lg^*z` vanish together ([Nee23, Lemma 6.5
  (iii)]).

## References

* [Nee23], Section 6.

## Tags

Grothendieck duality, projective bundle, support, finite Tor-dimension
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `k : U ⟶ Q` be the composite of a closed immersion and a quasi-compact open immersion.  By
the projection formula, `Lk^*G = 0` if and only if `Rk_*𝒪_U ⊗ G = 0`, for `G ∈ D_qc(Q)`. -/
theorem isZero_pull_iff_isZero_tensorObj_push {U V Q : AlgebraicSpaces B S hS} (i : U ⟶ V)
    (s : V ⟶ Q) (hi : IsClosedImmersion B S hS i.hom) (hs : IsOpenImmersion B S hS s.hom)
    (hsq : IsQuasiCompact B S hS s.hom) (hiq : IsQcqsHom i) (hk : IsQcqsHom (i ≫ s))
    (G : (AlgebraicSpace.Dqc Q).FullSubcategory) :
    IsZero ((pull (i ≫ s)).obj G.obj) ↔
      IsZero (tensorObj ((push (i ≫ s)).obj (structureDerived U)) G.obj) := by
  have hO : AlgebraicSpace.Dqc U (structureDerived U) :=
    qcohDerived_singleFunctor_structureModule (X := U.1) (hX := U.2)
  have := isIso_smallEtaleProjectionFormulaMap B S hS (i ≫ s) hk.qc hk.qs (structureDerived U) hO
    G.obj G.property
  let N := (pullQc (i ≫ s)).obj G
  let e : tensorObj ((push (i ≫ s)).obj (structureDerived U)) G.obj ≅ (push (i ≫ s)).obj N.obj :=
    asIso (smallEtaleProjectionFormulaMap B S hS (i ≫ s) (structureDerived U) G.obj) ≪≫
      (push (i ≫ s)).mapIso ((smallEtaleDerivedTensorProduct B S hS U).unitLeftIso N.obj)
  rw [e.isZero_iff]
  refine ⟨fun h ↦ (push (i ≫ s)).map_isZero h, fun h ↦ ?_⟩
  have h₁ : IsZero ((push (s ≫ 𝟙 Q)).obj ((push i).obj N.obj)) := by
    rw [Category.comp_id]
    exact h.of_iso ((smallEtaleDerivedPushforwardCompIso B S hS i s).app N.obj)
  have h₂ : IsZero ((push (𝟙 U ≫ i)).obj N.obj) := by
    rw [Category.id_comp]
    exact AlgebraicSpace.isZero_of_isZero_push_of_factorization s (𝟙 Q) hs hsq
      (isAffineHom_id Q.1) _ ((pushQc i hiq.qc hiq.qs).obj N).property h₁
  exact AlgebraicSpace.isZero_of_isZero_push_of_factorization (𝟙 U) i
    (isOpenImmersion_of_isIso B S hS (𝟙 U.1))
    (isQuasiCompact_of_isIso B S hS (𝟙 U.1)) (isAffineHom_of_isClosedImmersion B S hS i.hom hi) _
      N.property h₂

/-- For a commutative square `r ≫ i = i' ≫ s` and `p` after it, the pullbacks along `i ≫ p` and `r`
are the pullbacks along `p` and `i' ≫ s`. -/
private noncomputable def pullQcCompIsoOfCommSq {U V W Q Y : AlgebraicSpaces B S hS} {r : U ⟶ W}
    {i : W ⟶ Q} {i' : U ⟶ V} {s : V ⟶ Q} {p : Q ⟶ Y} (w : r ≫ i = i' ≫ s)
    (y : (AlgebraicSpace.Dqc Y).FullSubcategory) :
    (pullQc r).obj ((pullQc (i ≫ p)).obj y) ≅ (pullQc (i' ≫ s)).obj ((pullQc p).obj y) :=
  (pullQc r).mapIso ((quasicoherentDerivedModulePullbackCompIso i p).symm.app y) ≪≫
    (quasicoherentDerivedModulePullbackCompIso r i).app _ ≪≫
      eqToIso (congrArg (fun k ↦ (pullQc k).obj ((pullQc p).obj y)) w)

/-- **Lemma 6.5** (iii), over a Noetherian base `Y`: let `f = i ≫ p` with `i : W ⟶ Q` a closed
immersion and `p : Q ⟶ Y` proper, flat and of finite presentation, such that `F ⊗ p^×𝒪_Y = 0` only
for `F = 0`.  Let `U = W ×_Q V` for an open immersion `V ⟶ Q` with `V` Noetherian and `U ⟶ V`
perfect.  Then `Lr^*f^×y = 0` if and only if `Lr^*Lf^*y = 0`, for `y ∈ D_qc(Y)`. -/
theorem isZero_pullQc_upperTimes_iff_isZero_pullQc_pullQc {U V W Q Y : AlgebraicSpaces B S hS}
    {r : U ⟶ W} {i : W ⟶ Q} {i' : U ⟶ V} {s : V ⟶ Q} {p : Q ⟶ Y} (sql : IsPullback r i' i s)
    (hi : IsClosedImmersion B S hS i.hom) (hs : IsOpenImmersion B S hS s.hom)
    (hi' : Space.IsPerfect B S hS i'.hom) (hVN : IsNoetherian B S hS V.1)
    (hYN : IsNoetherian B S hS Y.1) (hpp : IsProper B S hS p.hom)
    (hpf : IsFlat B S hS p.hom) (hpfp : IsFinitePresentation B S hS p.hom) (hp : IsQcqsHom p)
    (hip : IsQcqsHom (i ≫ p))
    (hω : ∀ F : D B S hS Q, AlgebraicSpace.Dqc Q F → IsZero (tensorObj F
      ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)).obj) → IsZero F)
    (y : (AlgebraicSpace.Dqc Y).FullSubcategory) :
    IsZero ((pullQc r).obj ((upperTimes (i ≫ p) hip).obj y)) ↔
      IsZero ((pullQc r).obj ((pullQc (i ≫ p)).obj y)) := by
  have hQN := BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp
  have hip' := isProper_of_isClosedImmersion B S hS W.2 Q.2 i.hom hi
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom i hQN hip'
  have hiq := isQcqsHom_of_qcqs i hWN.1 hWN.2.1 hQN.2.1
  have hi'c : IsClosedImmersion B S hS i'.hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sql) hi
  have hi'q := isQcqsHom_of_isPullback sql hiq hVN.1 hVN.2.1
  have hsf := isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hs)
  have hk : IsQcqsHom (i' ≫ s) := isQcqsHom_of_qcqs _ hi'q.srcQc hi'q.srcQs hQN.2.1
  let P := (upperTimes p hp).obj y
  -- `Lr^*f^×y ≅ i'^×Ls^*p^×y`
  let e₁ : (pullQc r).obj ((upperTimes (i ≫ p) hip).obj y) ≅
      (upperTimes i' hi'q).obj ((pullQc s).obj P) :=
    (pullQc r).mapIso ((upperTimesCompIso i p hiq hp hip).app y) ≪≫ @asIso _ _ _ _ _
      (isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sql hiq hip' hWN hQN hVN hsf hi' P)
  -- `Lr^*Li^* ≅ Li'^*Ls^*`
  let e₂ (G : (AlgebraicSpace.Dqc Q).FullSubcategory) :
      (pullQc (i' ≫ s)).obj G ≅ (pullQc i').obj ((pullQc s).obj G) :=
    (quasicoherentDerivedModulePullbackCompIso i' s).symm.app G
  let e₃ := pullQcCompIsoOfCommSq (p := p) sql.w y
  have hk' := isZero_pull_iff_isZero_tensorObj_push i' s hi'c hs
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Q.2 hQN.2.1 hVN.1 s.hom) hi'q hk
  rw [e₁.isZero_iff,
    ← isZero_pullQc_iff_isZero_upperTimes_of_isClosedImmersion i' hi'c hi' hi'q hVN,
    ← (e₂ P).isZero_iff, e₃.isZero_iff, isZero_iff_isZero_obj, isZero_iff_isZero_obj]
  refine (hk' P).trans (Iff.trans ?_ (hk' ((pullQc p).obj y)).symm)
  exact (isZero_tensorObj_pull_iff_isZero_tensorObj_upperTimes p hp hYN.1 hpp hpf hpfp hω
    ((pushQc (i' ≫ s) hk.qc hk.qs).obj ⟨_, qcohDerived_singleFunctor_structureModule (X := U.1)
      (hX := U.2)⟩).property y).symm

/-- Let `q : P ⟶ Z` be a smooth proper morphism to a quasi-separated algebraic space that becomes,
after an étale surjective base change `θ : T ⟶ Z` from a quasi-compact quasi-separated scheme, the
projection of projective space, and let `p : Q ⟶ Y` be the base change of `q` to a Noetherian
algebraic space `Y`.  Then tensoring with `p^×𝒪_Y` reflects zero objects of `D_qc(Q)`. -/
theorem isZero_of_isZero_tensorObj_upperTimes_of_projectiveBundle
    {P Q Y Z : AlgebraicSpaces B S hS}
    {w : Q ⟶ P} {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z} (sqb : IsPullback w p q v) {n : ℕ}
    {T : BigFppfOver B S hS} [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)]
    {θ' : representedSpace (projectiveSpaceSite n T) ⟶ P} {θ : representedSpace T ⟶ Z}
    (sqθ : IsPullback θ' (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) q θ)
    (hθ : IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    (hZqs : IsQuasiSeparatedSpace Z) (hTqs : IsQuasiSeparatedSpace (representedSpace T))
    (hYN : IsNoetherian B S hS Y.1) (hp : IsQcqsHom p)
    (hqp : IsProper B S hS q.hom) (hqs : IsSmooth B S hS q.hom) {F : D B S hS Q}
    (hF : AlgebraicSpace.Dqc Q F) (h : IsZero (tensorObj F
      ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)).obj)) : IsZero F := by
  have sqY := IsPullback.of_hasPullback v θ
  have sqQ := IsPullback.of_hasPullback p (pullback.fst v θ)
  have hét : IsEtale B S hS (pullback.fst v θ).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqY.flip hθ
  have hYN₁ : IsNoetherian B S hS (pullback v θ).1 :=
    ⟨isQuasiCompactSpace_of_isPullback sqY hYN.1 hZqs
        (isQuasiCompactSpace_yoneda_obj B S hS inferInstance),
      isAbsolutelyQuasiSeparated_of_isPullback sqY hYN.2.1 hTqs,
      isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (pullback v θ).2 Y.2 _
        (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
          (isLocallyOfFinitePresentation_of_isEtale B S hS hét)) hYN.2.2⟩
  have hpp : IsProper B S hS p.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqb hqp
  have hps : IsSmooth B S hS p.hom :=
    (isSmooth_isStableUnderBaseChange B S hS).of_isPullback sqb hqs
  have hp₁ := isQcqsHom_of_isPullback sqQ hp hYN₁.1 hYN₁.2.1
  have hbig := sqQ.paste_horiz sqb
  rw [sqY.w] at hbig
  let l := sqθ.lift (pullback.fst p (pullback.fst v θ) ≫ w)
    (pullback.snd p (pullback.fst v θ) ≫ pullback.snd v θ) (by rw [Category.assoc]; exact hbig.w)
  have hsq : IsPullback l (pullback.snd p (pullback.fst v θ))
      (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) (pullback.snd v θ) := by
    refine IsPullback.of_right ?_ (sqθ.lift_snd _ _ _) sqθ
    rwa [sqθ.lift_fst]
  exact isZero_of_isZero_tensorObj_upperTimes_of_isPullback sqQ hp hp₁ hpp
    (isPerfect_of_isSmooth_of_isPullback sqQ hps)
    (BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp) hYN hYN₁
    (isFlat_of_isEtale B S hS hét) (isSurjective_of_isPullback B S hS sqY.flip hθs)
    (fun F hF h ↦ isZero_of_isZero_tensorObj_upperTimes_of_isPullback_projectiveSpace n T hsq
      hYN₁ hp₁ hF h) hF h

variable {U W X Y Z P Q : AlgebraicSpaces B S hS} {u : W ⟶ X} {i : W ⟶ Q} {j : X ⟶ P} {w : Q ⟶ P}
  {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z} {r : U ⟶ W}

/-- **Lemma 6.5** (iii), for Noetherian algebraic spaces: let `W = X ×_Z Y` be a cartesian square
with `v : Y ⟶ Z` flat, in which `g : X ⟶ Z` is the composite of a closed immersion `j : X ⟶ P` and
the projection `q : P ⟶ Z` of a projective bundle, and let `r : U ⟶ W` be an open subspace on which
`f : W ⟶ Y` has finite Tor-dimension.  Then `Lr^*Lu^*g^×z = 0` if and only if `Lr^*Lu^*Lg^*z = 0`,
for `z ∈ D_qc(Z)`.

Source statement: With the conventions of Notation 6.4, assume further that `θ_Z : \bar Z ⟶ Z` is
the identity map `id : Z ⟶ Z`, and that the quasicoherent sheaf `S' = V'` is a finite-rank vector
bundle on `Z`. Then the conclusions of Notation 6.4 (i), (ii) and (iii) are true.

The conclusion (iii) is that, for noetherian stacks and any `z ∈ D_qc(Z)`, `u'^*u^*g^×z = 0` if and
only if `u'^*u^*g^*z = 0`.  That `P` is a projective bundle is expressed by the étale covering `θ`
of `Z`, over which it is the projective space `ℙⁿ`. -/
@[paper Nee23 "6.5" "(iii), Noetherian algebraic spaces"]
theorem isZero_pullQc_pullQc_upperTimes_iff_of_projectiveBundle
    (sqt : IsPullback u i j w) (sqb : IsPullback w p q v)
    (hjq : IsQcqsHom (j ≫ q)) (hj : IsClosedImmersion B S hS j.hom)
    (hqp : IsProper B S hS q.hom) (hqs : IsSmooth B S hS q.hom)
    (hZN : IsNoetherian B S hS Z.1) (hYN :
      IsNoetherian B S hS Y.1)
    (hvf : IsFlat B S hS v.hom) (hr : IsOpenImmersion B S hS r.hom)
    (hrf : HasFiniteTorDimension (r ≫ i ≫ p)) {n : ℕ} {T : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)]
    {θ' : representedSpace (projectiveSpaceSite n T) ⟶ P} {θ : representedSpace T ⟶ Z}
    (sqθ : IsPullback θ' (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) q θ)
    (hθ : IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    (hTqs : IsQuasiSeparatedSpace (representedSpace T))
    (z : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsZero ((pullQc r).obj ((pullQc u).obj ((upperTimes (j ≫ q) hjq).obj z))) ↔
      IsZero ((pullQc r).obj ((pullQc u).obj ((pullQc (j ≫ q)).obj z))) := by
  have hpp : IsProper B S hS p.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqb hqp
  have hps : IsSmooth B S hS p.hom :=
    (isSmooth_isStableUnderBaseChange B S hS).of_isPullback sqb hqs
  have hQN := BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp
  have hp := isQcqsHom_of_qcqs p hQN.1 hQN.2.1 hYN.2.1
  have hi : IsClosedImmersion B S hS i.hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sqt) hj
  have hip := isQcqsHom_of_isPullback (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1
  obtain ⟨V, i', s, sql, hs, hVN, hi'⟩ := exists_isPullback_isPerfect_of_isOpenImmersion sqt sqb
    hj hqp hqs hYN hr
      (isPerfect_of_hasFiniteTorDimension_of_isOpenImmersion sqt sqb hj hqp hYN hr hrf)
  have h₀ := isIso_pullQc_map_upperTimesBaseChange_app_of_isSmooth sqt sqb hjq hj hqp hqs hZN hYN
    hvf hr hrf z
  let e₁ : (pullQc r).obj ((pullQc u).obj ((upperTimes (j ≫ q) hjq).obj z)) ≅
      (pullQc r).obj ((upperTimes (i ≫ p) hip).obj ((pullQc v).obj z)) := @asIso _ _ _ _ _ h₀
  let e₂ : (pullQc u).obj ((pullQc (j ≫ q)).obj z) ≅ (pullQc (i ≫ p)).obj ((pullQc v).obj z) :=
    (quasicoherentDerivedModulePullbackCompIso u (j ≫ q)).app z ≪≫
      eqToIso (congrArg (fun k ↦ (pullQc k).obj z) (sqt.paste_vert sqb).w) ≪≫
        (quasicoherentDerivedModulePullbackCompIso (i ≫ p) v).symm.app z
  rw [e₁.isZero_iff, ((pullQc r).mapIso e₂).isZero_iff]
  exact isZero_pullQc_upperTimes_iff_isZero_pullQc_pullQc sql hi hs hi' hVN hYN hpp
    (isFlat_of_isSmooth B S hS _ hps)
    ⟨isLocallyOfFinitePresentation_of_isSmooth B S hS hps, hp.qc, hp.qs⟩ hp hip
    (fun F hF h ↦ isZero_of_isZero_tensorObj_upperTimes_of_projectiveBundle sqb sqθ hθ hθs
      hZN.2.1 hTqs hYN hp hqp hqs hF h) _

end DCAG.Duality
