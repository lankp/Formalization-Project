/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineSeparated
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCoherent

/-!
# The upper shriek functor on étale charts

The functor `f^!` is compatible with composition and with étale localization, so on suitable affine
étale charts it is the upper shriek functor of a morphism of affine schemes.

## Main results

* `DCAG.Duality.nonempty_upperShriek_comp_iso`: `(f ∘ w)^! ≅ w^!f^!` on `D^+_qc`, for
  all compactifications.
* `DCAG.Duality.nonempty_upperShriek_pullQc_iso_of_isEtale`: `f^!` commutes with the
  restriction to étale charts of `Y` and `X`.
* `DCAG.Duality.exists_affine_charts_nonempty_upperShriek_iso`: on suitable affine
  étale charts, `f^!` is the upper shriek functor of a morphism of affine schemes.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `w : V ⟶ Y` and `f : Y ⟶ U` be morphisms of Noetherian algebraic spaces.  Then
`(f ∘ w)^!E ≅ w^!f^!E` for `E ∈ D^+_qc(U)` and all compactifications of `w`, of `f` and of `f ∘ w`
([GL26, Lemma 2.21]). -/
theorem nonempty_upperShriek_comp_iso {V Y U : AlgebraicSpaces B S hS} {w : V ⟶ Y} {f : Y ⟶ U}
    (hVN : IsNoetherian B S hS B.contains_terminal V.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (hUN : IsNoetherian B S hS B.contains_terminal U.1) (cw : Compactification w)
    (c : Compactification f)
    (c' : Compactification (w ≫ f)) (E : (Dqc U).FullSubcategory) (hE : DplusQc U E.obj) :
    Nonempty ((upperShriek c' hUN.1 hUN.2.1).obj E ≅
      (upperShriek cw hYN.1 hYN.2.1).obj ((upperShriek c hUN.1 hUN.2.1).obj E)) := by
  let D : RhoData w f := ⟨cw, c,
    (nonempty_compactification_p_comp_j cw c hYN.1 hUN.1 hUN.2.1).some⟩
  obtain ⟨e⟩ := nonempty_upperShriek_iso c' D.comp hUN hVN.1 hVN.2.1
  exact ⟨e.app E ≪≫ @asIso _ _ _ _ _ (isIso_rho_app_of_dplusQc D hUN hYN E hE)⟩

/-- Let `f : Y ⟶ X` be a morphism of Noetherian algebraic spaces with a compactification,
`s : U ⟶ X` étale with `U` Noetherian, `P = Y ×_X U` with projections `s'` and `f'`, and `w : V ⟶ P`
étale and separated with `P` and `V` Noetherian.  Then `(f' ∘ w)^!Ls^*E ≅ L(s' ∘ w)^*f^!E` for
`E ∈ D^+_qc(X)`: the isomorphism is the composite
`(f' ∘ w)^!Ls^*E ≅ w^!f'^!Ls^*E ≅ w^!Ls'^*f^!E ≅ Lw^*Ls'^*f^!E ≅ L(s' ∘ w)^*f^!E`, by
[GL26, Lemma 2.21], [GL26, Lemma 2.23] and [GL26b, Lemma 3.2]. -/
theorem nonempty_upperShriek_pullQc_iso_of_isEtale {V P U Y X : AlgebraicSpaces B S hS}
    {s' : P ⟶ Y} {f' : P ⟶ U} {f : Y ⟶ X} {s : U ⟶ X} (sq : IsPullback s' f' f s)
    (hVN : IsNoetherian B S hS B.contains_terminal V.1) (hPN :
      IsNoetherian B S hS B.contains_terminal P.1)
    (hUN : IsNoetherian B S hS B.contains_terminal U.1) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hs : IsEtale B S hS s.hom) {w : V ⟶ P} (hwsep : IsSeparated B S hS w.hom)
    (hw : IsEtale B S hS w.hom) (c : Compactification f) {φ : V ⟶ U} (hφ : φ = w ≫ f')
    (c' : Compactification φ) (E : (Dqc X).FullSubcategory) (hE : DplusQc X E.obj) :
    Nonempty ((upperShriek c' hUN.1 hUN.2.1).obj ((pullQc s).obj E) ≅
      (pullQc (w ≫ s')).obj ((upperShriek c hXN.1 hXN.2.1).obj E)) := by
  subst hφ
  obtain ⟨cw⟩ := nonempty_compactification w hPN.1 hPN.2.1 hwsep
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _ hw,
      isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal P.2 hPN.2.1 hVN.1 w.hom⟩
  have hF : DplusQc U ((pullQc s).obj E).obj :=
    ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale s hs _ hE.1,
      ((pullQc s).obj E).property⟩
  have h := isIso_shriekBaseChange_app_of_isFlat sq c hXN hUN (isFlat_of_isEtale B S hS hs) E hE
  obtain ⟨e⟩ := nonempty_upperShriek_comp_iso hVN hPN hUN cw (compactificationBaseChange sq c) c' _
    hF
  obtain ⟨e'⟩ := nonempty_upperShriek_iso_pullQc_of_isEtale hVN hPN hwsep hw cw
  exact ⟨e ≪≫ (upperShriek cw hPN.1 hPN.2.1).mapIso (@asIso _ _ _ _ _ h).symm ≪≫ e'.app _ ≪≫
    (quasicoherentDerivedModulePullbackCompIso w s').app _⟩

/-- **`f^!` on étale charts.**  Let `f : Y ⟶ X` be separated and of finite type, `X` Noetherian.
There are étale charts `s : U ⟶ X` and `t : V ⟶ Y` by affine schemes, `t` surjective and `U`
Noetherian, and a morphism of finite type `g : V ⟶ U` over `f`, such that `g^!Ls^*E ≅ Lt^*f^!E` for
every `E ∈ D^+_qc(X)`.  With `Y' = Y ×_X U`, its projections `s'` and `f'`, and an étale chart
`w : V ⟶ Y'`, one takes `t = s' ∘ w` and `g = f' ∘ w`; the isomorphism is that of
`nonempty_upperShriek_pullQc_iso_of_isEtale`.  The morphism `w` is quasi-affine
([GL26, Lemma 2.19]), hence separated. -/
theorem exists_affine_charts_nonempty_upperShriek_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hsep : IsSeparated B S hS f.hom)
    (hft : IsFiniteType B S hS f.hom) (c : Compactification f) :
    ∃ (U V : BigFppfOver B S hS) (s : representedSpace U ⟶ X) (t : representedSpace V ⟶ Y)
      (g : V ⟶ U) (hUN : IsNoetherian B S hS B.contains_terminal (representedSpace U).1),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj U) ∧
      LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) ∧
      IsEtale B S hS s.hom ∧ IsEtale B S hS t.hom ∧ IsSurjective B S hS t.hom ∧
      t ≫ f = representedSpaceMap B S hS g ≫ s ∧
      ∀ (c' : Compactification (representedSpaceMap B S hS g)) (E : (Dqc X).FullSubcategory),
        DplusQc X E.obj → Nonempty ((upperShriek c' hUN.1 hUN.2.1).obj ((pullQc s).obj E) ≅
          (pullQc t).obj ((upperShriek c hXN.1 hXN.2.1).obj E)) := by
  obtain ⟨Us, hUsurj, hUaff, hUN0, hUN, -⟩ := exists_noetherian_chart X hXN
  let s := chartToSpace B S hS X Us
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X Us
  have sq := IsPullback.of_hasPullback f s
  have hsnd : IsFiniteType B S hS (pullback.snd f s).hom :=
    isFiniteType_of_isPullback_of_isAlgebraicSpace B S hS (pullback f s).2 Y.2
      (chartSpace B S hS X Us).2 X.2
      (AlgebraicSpaces.isPullback_hom B S hS sq) hft
  have hsndsep : IsSeparated B S hS (pullback.snd f s).hom :=
    isSeparated_of_isPullback_algebraicSpaces B S hS sq hsep
  have hY'N : IsNoetherian B S hS B.contains_terminal (pullback f s).1 :=
    isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal (pullback f s).2
      (chartSpace B S hS X Us).2 _ hsnd (isQuasiSeparated_of_isSeparated B S hS hsndsep) hUN
  obtain ⟨Vt, hVsurj, hVaff, -, hVN, hwqa⟩ := exists_noetherian_chart (pullback f s) hY'N
  let w := chartToSpace B S hS (pullback f s) Vt
  have hwét : IsEtale B S hS w.hom := isEtale_chartToSpace B S hS (pullback f s) Vt
  let g : Vt.1.left ⟶ Us.1.left := yoneda.preimage (w ≫ pullback.snd f s).hom
  have hg : representedSpaceMap B S hS g = w ≫ pullback.snd f s :=
    ObjectProperty.hom_ext _ (yoneda.map_preimage _)
  have hgft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) := by
    have h := isLocallyOfFiniteType_comp' B S hS w.hom (pullback.snd f s).hom (pullback f s).2
      (chartSpace B S hS X Us).2 (isLocallyOfFiniteType_of_isEtale' B S hS _ hwét) hsnd.1
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← hg] at h
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 h
  refine ⟨Us.1.left, Vt.1.left, s, w ≫ pullback.fst f s, g, hUN, hUaff, hVaff, hUN0, hgft, hsét,
    isEtale_comp B S hS hwét (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét),
    isSurjective_comp B S hS hVsurj (isSurjective_of_isPullback B S hS sq.flip hUsurj), ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) hg.symm)))
  exact fun c' E hE ↦ nonempty_upperShriek_pullQc_iso_of_isEtale sq hVN hY'N hUN hXN hsét
    hwqa.isSeparated hwét c hg c' E hE

end DCAG.Duality
