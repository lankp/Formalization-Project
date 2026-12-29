/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceProper
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChangeAffineIso
public import TopicsForDerivedCategoriesInGeometry.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.Independence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartwiseBaseChangeSheafHomPseudoCoherent

/-!
# The base change map of `g^×` along a flat morphism, tested on a perfect generator

GL26 `lem:neeman188` (Lemma 2.23), second part, is used in GL26 along étale presentations
`s : U ⟶ X` from affine schemes (proofs of `lem:upper_shriek_coherent_cohomology` and of the
relative dualizing results), which are flat and quasi-affine but neither affine nor open immersions.
AxiomMath's reduction of Stacks 0E5I
(`AlgebraicGeometry.Space.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso`) is
stated for `g` affine.  `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects` is the form of this
reduction for `g` quasi-compact and quasi-separated, under three hypotheses on the base change `g'`:
`g'` is quasi-compact and quasi-separated, `L(g')^*R𝓗om(M, a(K)) ⟶ R𝓗om(L(g')^*M, L(g')^*a(K))` is
invertible, and `Rg'_*` reflects zero objects.  Compare [Nee23, Lemma 5.20 (ii)], and Lipman's
Lemma 4.6.5.

## Main results

* `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects`: The base change map of Stacks 0E5D is an
  isomorphism once it is on a perfect generator (the argument of Stacks 0E5I).
* `isIso_upperTimesBaseChange_app_of_isEtale_of_isIso_trace`: along an étale quasi-affine morphism,
  the base change map is an isomorphism if the trace maps at perfect objects are.
* `isIso_upperTimesBaseChange_app_of_isEtale`: GL26 Lemma 2.23, second part, case (2), along an
  étale quasi-affine morphism (`lem:neeman188`; Stacks 0E5I's argument).

## References

* [Nee23] Lemma 5.20.
* [GL26] Lemmas 2.23 and 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03WO, 0E5D, 0E5I, 0GG5.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
  (hYqs : IsQuasiSeparatedSpace Y)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsQuasiSeparatedSpace Y')
  (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)

/-- **The base change map after `Rf'_*𝐑𝓗om(L(g')^*M, -)`**: the diagram of [Nee23, Lemma 5.20] and
of Stacks 0E5I.  If the composite
`Lg^*Rf_*𝐑𝓗om(M, a(K)) ⟶ Lg^*𝐑𝓗om(Rf_*M, K) ⟶ 𝐑𝓗om(Lg^*Rf_*M, Lg^*K)`
is an isomorphism, then so is the image of the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)` of Stacks
0E5D under `Rf'_*𝐑𝓗om(L(g')^*M, -)`. -/
theorem isIso_push_sheafHom_map_upperTimesBaseChangeMap
    (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M.obj)
    (K : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hTr : IsIso ((smallEtaleDerivedModulePullback B S hS g).map
        (smallEtalePushforwardTrace B.contains_terminal f hXqc hXqs hYqs M K) ≫
      smallEtaleDerivedPullbackSheafHomMap g
        ((derivedModulePushforward B S hS f).obj M.obj) K.obj))
    (hTr' : IsIso (smallEtalePushforwardTrace B.contains_terminal f'
      (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hXqc hYqs hY'qc)
      (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hXqs hY'qs) hY'qs
      ((quasicoherentDerivedModulePullback g').obj M)
      ((quasicoherentDerivedModulePullback g).obj K)))
    (hρ' : IsIso (smallEtaleDerivedPullbackSheafHomMap g' M.obj
      ((quasicoherentDerivedRightAdjoint B.contains_terminal f hXqc hXqs hYqs).obj K).obj)) :
    IsIso ((derivedModulePushforward B S hS f').map (((smallEtaleDerivedSheafHom B S hS X').obj
      (op ((quasicoherentDerivedModulePullback g').obj M).obj)).map
        ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs hY'qc
          hY'qs
          hTor).app K).hom)) := by
  have hfqc := isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y.2 hYqs hXqc f.hom
  have hfqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal X.2
    hXqs f.hom
  have hBCM : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w M.obj) :=
    isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs hTor
      M.obj M.property
  have hBCH : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w
      (((smallEtaleDerivedSheafHom B S hS X).obj (op M.obj)).obj
        ((quasicoherentDerivedRightAdjoint B.contains_terminal f hXqc hXqs hYqs).obj K).obj)) :=
    isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs hTor _
      (qcohDerived_smallEtaleDerivedSheafHom X _ _
        (Or.inr ⟨hM, ((quasicoherentDerivedRightAdjoint B.contains_terminal f hXqc hXqs hYqs).obj
          K).property⟩))
  have h := smallEtalePushforwardTrace_baseChange B.contains_terminal sq hXqc hXqs hYqs hY'qc hY'qs
    hTor M K
  have h₀ := (congrArg IsIso h).mpr ((smallEtaleDerivedPullbackSheafHomMap_eq g _ _) ▸ hTr)
  have h₂ := isIso_of_isIso_comp₅ _ _ _ _ _ ?_ ?_ ?_ ?_ h₀
  rotate_left
  · exact hBCH
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _
      ((smallEtaleDerivedPullbackSheafHomMap_eq g' _ _) ▸ hρ')
  · exact hTr'
  · exact NatIso.hom_app_isIso _ _
  exact h₂

/-- **The base change map of Stacks 0E5D is an isomorphism once it is on a perfect generator**
(the argument of Stacks 0E5I; AxiomMath's
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso` with the affineness of `g`
replaced by the three facts about `g'` it was used for). -/
theorem isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects
    (hg'qc : IsQuasiCompact B S hS g'.hom) (hg'qs : IsQuasiSeparated B S hS g'.hom)
    (M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M.obj)
    (hMgen : (ObjectProperty.singleton M).IsWeakTriangulatedGenerator)
    (K : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hTr : IsIso (smallEtalePushforwardTrace B.contains_terminal f hXqc hXqs hYqs M K))
    (hTr' : IsIso (smallEtalePushforwardTrace B.contains_terminal f'
      (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hXqc hYqs hY'qc)
      (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hXqs hY'qs) hY'qs
      ((quasicoherentDerivedModulePullback g').obj M)
      ((quasicoherentDerivedModulePullback g).obj K)))
    (hρ : IsIso (smallEtaleDerivedPullbackSheafHomMap g
      ((derivedModulePushforward B S hS f).obj M.obj) K.obj))
    (hρ' : IsIso (smallEtaleDerivedPullbackSheafHomMap g' M.obj
      ((quasicoherentDerivedRightAdjoint B.contains_terminal f hXqc hXqs hYqs).obj K).obj))
    (hrefl : ∀ E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X'.1 X'.2,
      IsZero ((quasicoherentDerivedPushforward B S hS g' hg'qc hg'qs).obj E) → IsZero E) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs
      hY'qc hY'qs
      hTor).app K) := by
  have h₂ := isIso_push_sheafHom_map_upperTimesBaseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs hTor M
    hM K (@IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hTr) hρ) hTr' hρ'
  -- the generator `L(g')^*M` of `D_QCoh(𝒪_{X'})`
  let G := (quasicoherentDerivedModulePullback g').obj M
  have := (quasicoherentDerivedModuleAdjunction B S hS g' hg'qc hg'qs).left_adjoint_additive
  have hgen : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator :=
    ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero
      (quasicoherentDerivedModuleAdjunction B S hS g' hg'qc hg'qs)
      hrefl hMgen
  refine Pretriangulated.isIso_of_generator_hom_bijective G hgen _ fun P hP ↦ ?_
  obtain ⟨Y₀, a, e, hY₀⟩ := hP
  rw [ObjectProperty.singleton_iff] at hY₀
  subst hY₀
  have hD := InternalHomTrace.bijective_comp_of_isIso_map
    ((smallEtaleDerivedModuleAdjunction B S hS f').comp
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X' G.obj)) _ h₂
    ((structureDerived Y')⟦a⟧)
  let eD := pullbackStructureShiftTensorIso f' G.obj a ≪≫
    (((QcohDerived B S hS X').ι.commShiftIso a).app G).symm ≪≫
      (QcohDerived B S hS X').ι.mapIso e.symm
  let α :=
    (quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs hY'qc hY'qs
      hTor).app K
  let e (T : Space.QuasicoherentDerivedCategory.{u, u} B S hS X'.1 X'.2) : (P ⟶ T) ≃ (_ ⟶ T.obj) :=
    (QcohDerived B S hS X').fullyFaithfulι.homEquiv.trans eD.symm.homFromEquiv
  have key : e _ ∘ (fun φ : P ⟶ _ ↦ φ ≫ α) = (fun u ↦ u ≫ α.hom) ∘ e _ :=
    funext fun φ ↦ (Category.assoc eD.hom φ.hom α.hom).symm
  exact (Function.Bijective.of_comp_iff' (e _).bijective _).1
    ((congrArg Function.Bijective key).mpr (hD.comp (e _).bijective))

end Square

section Etale

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **The base change map along an étale quasi-affine morphism, from the trace maps** (the argument
of Stacks 0E5I): in a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z` proper, `v : Y ⟶ Z` étale and
quasi-affine, `X` and `Y` Noetherian, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an
isomorphism if the trace maps of `g` at `(M, E)` and of `f` at `(Lu^*M, Lv^*E)` are, for every
perfect `M`.

The other hypotheses of `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects`: `R𝓗om` commutes
with the étale pullbacks `Lv^*`, `Lu^*` (AxiomMath's
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`); `Ru_*` reflects zero objects, `u` being
quasi-affine (Stacks 03WO; GL26 Lemma 3.2,
`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`). -/
theorem isIso_upperTimesBaseChange_app_of_isEtale_of_isIso_trace (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hv : IsEtale B S hS v.hom)
    (hvqa : AlgebraicSpace.IsQuasiAffineHom v) (hvf : IsFlat B S hS v.hom)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hTr : ∀ M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M.obj →
        IsIso (smallEtalePushforwardTrace B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs M E))
    (hTr' : ∀ M : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M.obj →
        IsIso (smallEtalePushforwardTrace B.contains_terminal f
          (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hg.srcQc hg.tgtQs hYN.1)
          (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hg.srcQs hYN.2.1) hYN.2.1
          ((quasicoherentDerivedModulePullback u).obj M)
          ((quasicoherentDerivedModulePullback v).obj E))) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom f hYN
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp)
  have hsq := AlgebraicSpaces.isPullback_hom B S hS sq
  have hu : IsEtale B S hS u.hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hsq W.2 X.2 Y.2 Z.2 hv
  have huqa : AlgebraicSpace.IsQuasiAffineHom u :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback hsq.flip hvqa
  have huqc : IsQuasiCompact B S hS u.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXN.2.1 hWN.1 u.hom
  have huqs : IsQuasiSeparated B S hS u.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal W.2 hWN.2.1
      u.hom
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS B.contains_terminal X hg.srcQc
      hg.srcQs
  have hM := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  rw [upperTimesBaseChange_eq]
  exact isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects sq hg.srcQc hg.srcQs hg.tgtQs
    hYN.1 hYN.2.1 (torIndependent_of_isFlat g hvf) huqc huqs M hM hMgen E (hTr M hM) (hTr' M hM)
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale v hv _ _)
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale u hu _ _)
    (fun E' hE' ↦ (isZero_iff_isZero_obj _).2
      (DCAG.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom u huqa hWN.1
        hWN.2.1 hXN.2.1 E'.obj E'.property ((isZero_iff_isZero_obj _).1 hE')))

/-- **GL26 Lemma 2.23, second part, case (2), along an étale quasi-affine morphism**
(`lem:neeman188`; Stacks 0E5I's argument; [Nee23, Lemma 5.20 (ii)]): in a cartesian square
`W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper and `v : Y ⟶ Z` étale and
quasi-affine (for instance an étale presentation by an affine scheme, GL26
`lem:quasi_affine_diagonal`), the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an
isomorphism for every `E ∈ D^+_qc(Z)`.

It is `isIso_upperTimesBaseChange_app_of_isEtale_of_isIso_trace`: the trace maps at `(M, E)` and
`(Lu^*M, Lv^*E)` for a perfect `M` are invertible (Stacks 0GG5, AxiomMath's
`isIso_smallEtalePushforwardTrace_of_isProper`). -/
@[paper GL26 "lem:neeman188" "second part (2), v étale quasi-affine"]
theorem isIso_upperTimesBaseChange_app_of_isEtale (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hZN : IsNoetherian B S hS B.contains_terminal Z.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (hv : IsEtale B S hS v.hom) (hvqa : AlgebraicSpace.IsQuasiAffineHom v)
    (hvf : IsFlat B S hS v.hom) (E : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hE : DplusQc Z E.obj) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom f hYN hfp
  refine isIso_upperTimesBaseChange_app_of_isEtale_of_isIso_trace sq hg hgp hXN hYN hv hvqa hvf E
    (fun M hM ↦ ?_) fun M hM ↦ ?_
  · have hLM := (isPseudoCoherent_iff_isCoherent_homology B.contains_terminal X hXN M).1
      (RingedSite.isPseudoCoherent_of_isPerfect_general _ hM)
    exact isIso_smallEtalePushforwardTrace_of_isProper B.contains_terminal g hgp hXN hZN M.obj
      ⟨hLM.1, hLM.2⟩
      E.obj hE
  · have hLuM := (isPseudoCoherent_iff_isCoherent_homology B.contains_terminal W hWN
      ((quasicoherentDerivedModulePullback u).obj M)).1
      (RingedSite.isPseudoCoherent_of_isPerfect_general _
        (isPerfect_smallEtaleDerivedModulePullback u M.obj hM))
    exact isIso_smallEtalePushforwardTrace_of_isProper B.contains_terminal f hfp hWN hYN
      ((quasicoherentDerivedModulePullback u).obj M).obj ⟨hLuM.1, hLuM.2⟩
      ((quasicoherentDerivedModulePullback v).obj E).obj
      ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale v hv E.obj hE.1,
        ((quasicoherentDerivedModulePullback v).obj E).property⟩

end Etale

end DCAG.Duality

#print axioms
    DCAG.Duality.isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale
