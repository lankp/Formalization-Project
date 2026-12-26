/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.QuasiAffineSeparated
import FourierMukai.Duality.Nagata
import FourierMukai.Duality.Projective
import FourierMukai.Duality.RepresentedShriek
import FourierMukai.Duality.ShriekBounded
import FourierMukai.RelativelyPerfect.EtaleLocality
import FourierMukai.RelativelyQuasiPerfect.DualQuasiPerfect

/-!
# GL26 Lemma 5.15 over algebraic spaces: `f^!` preserves `D^+_coh`

Guisado Villalgordo–Lank (GL26), **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`): for
`f : Y ⟶ X` a separated morphism of finite presentation between Noetherian algebraic spaces,
`f^! D^+_coh(X) ⊆ D^+_coh(Y)`.

`dplusCoh_upperShriek_obj` proves it in the form consumed by GL26 Lemma 8.5: for every
compactification `c` of `f` (`f^! = Lj^*p^×`) and `E ∈ D^+_coh(X)`, `f^!E ∈ D^+_coh(Y)`, with
`D^+_coh` stated through the cohomology sheaves (`AlgebraicSpace.DplusCoh`).

The proof works over affine étale charts `s : U ⟶ X` and `t : V ⟶ Y' = Y ×_X U`
(`exists_noetherian_chart`), with `V' = V ×_{Y'} V` and projections `t₁, t₂ : V' ⟶ V`:
* `exists_compactification_dplusCoh_upperShriek_upperShriek`: on `V`, `t^!f'^! ≅ (f' ∘ t)^!`
  (Lemma 2.21 case (4), `isIso_rho_app_of_dplusQc`, with the data from Nagata,
  `nonempty_compactification`), and `(f' ∘ t)^!` preserves `D^+_coh` for a compactification by a
  projective scheme (`exists_compactification_dplusCoh_upperShriek`: Stacks 0E6E, 0AU1), hence for
  every one (`nonempty_upperShriek_iso`);
* `dplusCoh_upperShriek_obj_of_isAffine`: on `V'`, `Lt₂^*Lt^*f'^! ≅ t₂^!Lt^*f'^! ≅ Lt₁^*t^!f'^!`
  (Stacks 0FWI, `nonempty_upperShriek_representedSpaceMap_iso_pullQc`; `V'` is a scheme because `t`
  is quasi-affine; Lemma 2.23, `isIso_shriekBaseChange_app_of_isEtale`), and `D^+_coh` descends
  along the chart `t ∘ t₂` of `Y'` (Stacks 07UB);
* `dplusCoh_upperShriek_obj`: `Ls'^*f^! ≅ f'^!Ls^*` (Lemma 2.23), and descent along
  `s'` (Stacks 07UB, `dplusCoh_of_pull_of_isEtale_of_isSurjective`).

## Main results

* `exists_affine_surjective_chart`: An affine étale chart surjective on points.
* `exists_noetherian_chart`: Chart data.
* `dplusCoh_of_pull_of_isEtale_of_isSurjective`: `D^+_coh` descends along étale surjective morphisms
  of Noetherian algebraic spaces.
* `nonempty_compactification_p_comp_j`: The third compactification in the data defining `ρ`: for
  compactifications `c₁` of `f` and `c₂` of `g` with quasi-compact and quasi-separated targets,
  `p₁ ∘ j₂` has a compactification.
* `exists_compactification_dplusCoh_upperShriek_upperShriek`: `t^!f'^!` on an affine étale chart.
* `Compactification.precomp`, `upperShriekPrecompIso`: `(f ∘ w)^! ≅ Lw^*f^!` for an open
  immersion `w`.
* `dplusCoh_upperShriek_obj_of_isAffine`: `f'^!` preserves `D^+_coh` over an affine base.
* `dplusCoh_upperShriek_obj`: GL26 Lemma 5.15
  (`lem:upper_shriek_coherent_cohomology`).
-/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An affine étale chart surjective on points** of a quasi-compact algebraic space
(Stacks 03H6 for quasi-compact spaces: AxiomMath's
`isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`). -/
theorem exists_affine_surjective_chart (X : AlgebraicSpaces B S hS)
    (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ U : SmallEtale B S hS X.1, IsSurjective B S hS U.1.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := by
  obtain ⟨W, c, hW, hcs, hce⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  exact ⟨⟨CostructuredArrow.mk c, presheaf_etale_of_isEtale B S hS hce⟩,
    isSurjective_of_presheafSurjective B S hS c hcs, hW⟩

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **Chart data**: a Noetherian algebraic space has an étale chart, surjective on points, by an
affine Noetherian scheme; the chart map is quasi-affine. -/
theorem exists_noetherian_chart (X : AlgebraicSpaces B S hS) (hXN : IsNoetherian B S hS hZ X.1) :
    ∃ U : SmallEtale B S hS X.1, IsSurjective B S hS U.1.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsNoetherian B S hS hZ (chartSpace B S hS X U).1 ∧
      AlgebraicSpace.IsQuasiAffineHom (chartToSpace B S hS X U) := by
  obtain ⟨U, hsurj, haff⟩ := exists_affine_surjective_chart X hXN.1
  have hLN : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} => IsLocallyNoetherian T)
      X.2).1 hXN.2.2 U.1.left U.1.hom U.2
  have := haff
  have := hLN
  have hN : IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) := {}
  refine ⟨U, hsurj, haff, hN, ⟨isQuasiCompactSpace_yoneda_obj B S hS
      (inferInstanceAs (CompactSpace ((BigFppfOver.toScheme B S hS).obj U.1.left))),
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS hZ _).2
      (inferInstanceAs (QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U.1.left))),
    hasEtaleLocalProperty_of_representable B S hS _ _ U.1.left (Iso.refl _) hLN⟩,
    AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hZ hXN.2.1 U.1.left inferInstance _⟩

/-- **Stacks 07UB for `D^+_coh` along an étale surjective morphism of Noetherian algebraic spaces**:
for `f : V ⟶ Y` étale and surjective and `E ∈ D_qc(Y)`, if `Lf^*E ∈ D^+_coh(V)` then
`E ∈ D^+_coh(Y)`. -/
theorem dplusCoh_of_pull_of_isEtale_of_isSurjective {V Y : AlgebraicSpaces B S hS} (f : V ⟶ Y)
    (hf : IsEtale B S hS f.hom) (hsurj : IsSurjective B S hS f.hom)
    (hVN : IsNoetherian B S hS hZ V.1) (hYN : IsNoetherian B S hS hZ Y.1)
    (E : (Dqc Y).FullSubcategory) (h : AlgebraicSpace.DplusCoh V ((pullQc f).obj E).obj) :
    AlgebraicSpace.DplusCoh Y E.obj := by
  obtain ⟨U, hUsurj, -, -, hUN, -⟩ := exists_noetherian_chart hZ V hVN
  let t := chartToSpace B S hS V U
  have ht : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS V U
  exact AlgebraicSpace.dplusCoh_of_pull_chart Y
    ⟨CostructuredArrow.mk (t ≫ f).hom, presheaf_etale_of_isEtale B S hS
      (isEtale_comp B S hS ht hf)⟩
    (isSurjective_comp B S hS hUsurj hsurj) hYN.2.2 E.property
    (Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso
      ((quasicoherentDerivedModulePullbackCompIso t f).app E))
      (AlgebraicSpace.dplusCoh_pull_of_isFlat t (isFlat_of_isEtale B S hS ht) hUN.2.2 h))

/-- The third compactification in the data defining `ρ`: for compactifications `c₁` of `f` and
`c₂` of `g` with qcqs targets, `p₁ ∘ j₂` (separated and of finite type) has a compactification
(Stacks 0F4D). -/
theorem nonempty_compactification_p_comp_j {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y}
    {g : Y ⟶ X} (c₁ : Compactification f) (c₂ : Compactification g)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    Nonempty (Compactification (c₁.p ≫ c₂.j)) := by
  have h₂ := qcqs_compactification_space hZ c₂ hXqc hXqs
  have hj₂sep : IsSeparated B S hS c₂.j.hom :=
    isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS c₂.isOpenImmersion_j)
  have hj₂ft : IsFiniteType B S hS c₂.j.hom :=
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _
        (isEtale_of_isOpenImmersion B S hS c₂.isOpenImmersion_j),
      isQuasiCompact_of_isQuasiCompactSpace B S hS hZ c₂.space.2 h₂.2 hYqc c₂.j.hom⟩
  exact nonempty_compactification hZ (c₁.p ≫ c₂.j) h₂.1 h₂.2
    (isSeparated_comp B S hS c₁.p.hom c₂.j.hom c₁.isProper_p.1 hj₂sep)
    (isFiniteType_comp B S hS c₁.space.2 Y.2 c₂.space.2 c₁.p.hom c₂.j.hom c₁.isProper_p.2.1 hj₂ft)

/-- **`(f' ∘ t)^!` on an affine étale chart**: for `f' : Y' ⟶ h_{T_U}` separated and locally of
finite type from a Noetherian space to an affine Noetherian scheme, a compactification `cB` of `f'`,
`F ∈ D^+_coh(h_{T_U})` and an affine étale chart `t : V ⟶ Y'` with `V` Noetherian, there is a
compactification of `t` with `t^!f'^!F ∈ D^+_coh(V)`: `t^!f'^!F ≅ (f' ∘ t)^!F` (`ρ`, Lemma 2.21
case (4)), and `f' ∘ t` is a morphism of finite type between affine Noetherian schemes, for which
`exists_compactification_dplusCoh_upperShriek` (Stacks 0AU1) and the independence of the
compactification apply. -/
theorem exists_compactification_dplusCoh_upperShriek_upperShriek {Y' : AlgebraicSpaces B S hS}
    {TU : BigFppfOver B S hS} {f' : Y' ⟶ representedSpace TU}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TU)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TU)]
    (hUN : IsNoetherian B S hS hZ (representedSpace TU).1) (hY'N : IsNoetherian B S hS hZ Y'.1)
    (hft : IsLocallyOfFiniteType B S hS f'.hom) (cB : Compactification f')
    (F : (AlgebraicSpace.Dqc (representedSpace TU)).FullSubcategory)
    (hF : FourierMukai.AlgebraicSpace.DplusCoh (representedSpace TU) F.obj)
    (Ut : SmallEtale B S hS Y'.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Ut.1.left)]
    (hVN : IsNoetherian B S hS hZ (chartSpace B S hS Y' Ut).1) :
    ∃ ct : Compactification (chartToSpace B S hS Y' Ut),
      FourierMukai.AlgebraicSpace.DplusCoh (chartSpace B S hS Y' Ut)
        ((upperShriek ct hY'N.1 hY'N.2.1).obj ((upperShriek cB hUN.1 hUN.2.1).obj F)).obj := by
  let tV := chartToSpace B S hS Y' Ut
  have hét : IsEtale B S hS tV.hom := isEtale_chartToSpace B S hS Y' Ut
  -- `f' ∘ t` is represented by a morphism of the site
  let g : Ut.1.left ⟶ TU := yoneda.preimage (tV ≫ f').hom
  have hg : representedSpaceMap B S hS g = tV ≫ f' :=
    ObjectProperty.hom_ext _ (yoneda.map_preimage _)
  have hgsep : IsSeparated B S hS (tV ≫ f').hom := by
    rw [← hg]
    exact (isSeparated_yoneda_map_iff B S hS g).2 inferInstance
  have htsep : IsSeparated B S hS tV.hom := isSeparated_of_comp B S hS tV.hom f'.hom hgsep
  have htft : IsFiniteType B S hS tV.hom :=
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _ hét,
      isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y'.2 hY'N.2.1 hVN.1 tV.hom⟩
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) := by
    have h := isLocallyOfFiniteType_comp' B S hS tV.hom f'.hom Y'.2 (representedSpace TU).2
      htft.1 hft
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← hg] at h
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 h
  -- `t^!` through a Nagata compactification, `ρ(t, f')`
  let ct := (nonempty_compactification hZ tV hY'N.1 hY'N.2.1 htsep htft).some
  let c₃ := (nonempty_compactification_p_comp_j hZ ct cB hY'N.1 hUN.1 hUN.2.1).some
  let D : RhoData tV f' := ⟨ct, cB, c₃⟩
  have hρ := isIso_rho_app_of_dplusQc D hUN hY'N F ⟨hF.1, F.property⟩
  -- a compactification of `f' ∘ t` along which `D^+_coh` is preserved
  have key : ∀ (φ : chartSpace B S hS Y' Ut ⟶ representedSpace TU)
      (_ : representedSpaceMap B S hS g = φ), ∃ c : Compactification φ,
        FourierMukai.AlgebraicSpace.DplusCoh (chartSpace B S hS Y' Ut)
          ((upperShriek c hUN.1 hUN.2.1).obj F).obj := by
    intro φ hφ
    subst hφ
    exact exists_compactification_dplusCoh_upperShriek hZ g hUN.1 hUN.2.1 F hF
  obtain ⟨c'', hc''⟩ := key _ hg
  obtain ⟨eI⟩ := nonempty_upperShriek_iso D.comp c'' hUN hVN.1 hVN.2.1
  exact ⟨ct, FourierMukai.Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso
    ((eI.app F).symm ≪≫ @asIso _ _ _ _ ((rho D hUN hY'N).app F) hρ)) hc''⟩

/-- The compactification `Z ⟶ Y ⟶ Y' ⟶ X` of `f ∘ w`, for a compactification `Y ⟶ Y' ⟶ X` of `f` and
an open immersion `w : Z ⟶ Y`. -/
def Compactification.precomp {Z Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (w : Z ⟶ Y) (hw : IsOpenImmersion B S hS w.hom) {g : Z ⟶ X} (hg : w ≫ f = g) :
    Compactification g where
  space := c.space
  j := w ≫ c.j
  p := c.p
  isOpenImmersion_j := isOpenImmersion_comp B S hS _ _ hw c.isOpenImmersion_j
  isProper_p := c.isProper_p
  fac := by rw [Category.assoc, c.fac, hg]

/-- `(f ∘ w)^! ≅ Lw^*f^!` for an open immersion `w`, for the compactification
`Compactification.precomp` of `f ∘ w`. -/
def upperShriekPrecompIso {Z Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (w : Z ⟶ Y) (hw : IsOpenImmersion B S hS w.hom) {g : Z ⟶ X} (hg : w ≫ f = g)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    upperShriek (c.precomp w hw hg) hXqc hXqs ≅ upperShriek c hXqc hXqs ⋙ pullQc w :=
  Functor.isoWhiskerLeft (upperTimes c.p (pQcqs hZ c hXqc hXqs))
      (quasicoherentDerivedModulePullbackCompIso w c.j).symm ≪≫
    (Functor.associator _ _ _).symm

/-- **`f'^!` preserves `D^+_coh` over an affine base**: for `f' : Y' ⟶ h_{T_U}` separated and
locally of finite type from a Noetherian space to an affine Noetherian scheme and a compactification
`cB` of `f'`, `f'^!F ∈ D^+_coh(Y')` for `F ∈ D^+_coh(h_{T_U})`.

Let `t : V ⟶ Y'` be an affine étale chart, surjective, and `t₁, t₂ : V' = V ×_{Y'} V ⟶ V` the
projections.  Then `f'^!F ∈ D^+_qc(Y')` (Lemma 5.14) and
`Lt₂^*Lt^*f'^!F ≅ t₂^!Lt^*f'^!F`: as `t` is quasi-affine, `V'` is a scheme, and Stacks 0FWI
(`nonempty_upperShriek_representedSpaceMap_iso_pullQc`) applies to the étale morphism `t₂` of
schemes.  Moreover `t₂^!Lt^*f'^!F ≅ Lt₁^*t^!f'^!F` (Lemma 2.23,
`isIso_shriekBaseChange_app_of_isEtale`), which is in `D^+_coh(V')` because `t^!f'^!F ∈ D^+_coh(V)`
(`exists_compactification_dplusCoh_upperShriek_upperShriek`).  These are isomorphisms for the one
object `F`; their naturality in `F` is not used.  The morphism `t ∘ t₂` is an étale
chart of `Y'`, surjective, and `D^+_coh` descends along it (Stacks 07UB). -/
theorem dplusCoh_upperShriek_obj_of_isAffine {Y' : AlgebraicSpaces B S hS}
    {TU : BigFppfOver B S hS} {f' : Y' ⟶ representedSpace TU}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TU)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TU)]
    (hUN : IsNoetherian B S hS hZ (representedSpace TU).1) (hY'N : IsNoetherian B S hS hZ Y'.1)
    (hft : IsLocallyOfFiniteType B S hS f'.hom) (cB : Compactification f')
    (F : (AlgebraicSpace.Dqc (representedSpace TU)).FullSubcategory)
    (hF : FourierMukai.AlgebraicSpace.DplusCoh (representedSpace TU) F.obj) :
    FourierMukai.AlgebraicSpace.DplusCoh Y' ((upperShriek cB hUN.1 hUN.2.1).obj F).obj := by
  obtain ⟨Ut, htsurj, htaff, _, hVN, htqa⟩ := exists_noetherian_chart hZ Y' hY'N
  have := htaff
  let t := chartToSpace B S hS Y' Ut
  have hét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS Y' Ut
  let G := (upperShriek cB hUN.1 hUN.2.1).obj F
  have hG : DplusQc Y' G.obj := dplusQc_upperShriek cB hUN F ⟨hF.1, F.property⟩
  obtain ⟨ct, hct⟩ :=
    exists_compactification_dplusCoh_upperShriek_upperShriek hZ hUN hY'N hft cB F hF Ut hVN
  -- the projections of `V' = V ×_{Y'} V`
  have sq := isPullback_selfFibre t
  have h₁ét : IsEtale B S hS (selfFibreFst t).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq.flip hét
  have h₂ét : IsEtale B S hS (selfFibreSnd t).hom := isEtale_of_isPullback B S hS _ _ _ _ sq hét
  have h₂q : IsQcqsHom hZ (selfFibreSnd t) :=
    isQcqsHom_of_isPullback sq (isQcqsHom_of_qcqs hZ t hVN.1 hVN.2.1 hY'N.2.1) hVN.1 hVN.2.1
  have hV'N : IsNoetherian B S hS hZ (selfFibre t).1 :=
    ⟨h₂q.srcQc, h₂q.srcQs, isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (selfFibre t).2
      (chartSpace B S hS Y' Ut).2 (selfFibreSnd t).hom
      (isLocallyOfFiniteType_of_isEtale' B S hS _ h₂ét) hVN.2.2⟩
  -- `V'` is a scheme `W`, because `t` is quasi-affine and `V` is affine; `g₂ : W ⟶ V` is `t₂`
  obtain ⟨W, -, ⟨eW⟩⟩ := htqa ⟨Ut.1.left, htaff⟩ t.hom
  let w : representedSpace W ⟶ selfFibre t := ObjectProperty.homMk eW.hom
  have hwop : IsOpenImmersion B S hS w.hom := isOpenImmersion_of_isIso B S hS eW.hom
  have hwét : IsEtale B S hS w.hom := isEtale_of_isIso B S hS eW.hom
  have hWN := isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (representedSpace W).2
    (selfFibre t).2 w.hom (isLocallyOfFiniteType_of_isEtale' B S hS _ hwét) hV'N.2.2
  let g₂ : W ⟶ Ut.1.left := yoneda.preimage (w ≫ selfFibreSnd t).hom
  have hg₂' : yoneda.map g₂ = (w ≫ selfFibreSnd t).hom := yoneda.map_preimage _
  have hg₂ : w ≫ selfFibreSnd t = representedSpaceMap B S hS g₂ :=
    ObjectProperty.hom_ext _ hg₂'.symm
  have hg₂ét : Etale ((BigFppfOver.toScheme B S hS).map g₂) := by
    refine (presheaf_yoneda_map_iff B S hS inferInstance g₂).1
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 ?_)
    rw [hg₂']
    exact isEtale_comp B S hS hwét h₂ét
  have htq₂ : AlgebraicSpace.IsQuasiAffineHom (selfFibreSnd t) :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sq) htqa
  have hg₂sep : AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g₂) := by
    rw [← isSeparated_yoneda_map_iff B S hS g₂, hg₂']
    exact isSeparated_comp B S hS _ _
      (isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS hwop))
      htq₂.isSeparated
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj W) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      (isQuasiCompactSpace_of_iso B S hS eW.symm hV'N.1)
  -- `Lw^*Lt₂^*Lt^*f'^!F ≅ Lg₂^*Lt^*f'^!F ≅ g₂^!Lt^*f'^!F ≅ Lw^*t₂^!Lt^*f'^!F ≅ Lw^*Lt₁^*t^!f'^!F`
  have h23 := isIso_shriekBaseChange_app_of_isEtale sq ct hY'N hVN (isFlat_of_isEtale B S hS hét)
    hét htqa G hG
  let c₂ := (compactificationBaseChange sq ct).precomp w hwop hg₂
  obtain ⟨e⟩ := nonempty_upperShriek_representedSpaceMap_iso_pullQc hZ g₂ hVN c₂ ((pullQc t).obj G)
    ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale t hét _ hG.1,
      ((pullQc t).obj G).property⟩
  let q := selfFibreSnd t ≫ t
  let e' : (pullQc w).obj ((pullQc (selfFibreFst t)).obj
      ((upperShriek ct hY'N.1 hY'N.2.1).obj G)) ≅ (pullQc (w ≫ q)).obj G :=
    (pullQc w).mapIso (@asIso _ _ _ _
        ((shriekBaseChange sq ct hY'N hVN (isFlat_of_isEtale B S hS hét)).app G) h23) ≪≫
      (upperShriekPrecompIso hZ (compactificationBaseChange sq ct) w hwop hg₂ hVN.1
        hVN.2.1).symm.app _ ≪≫
      e ≪≫ (quasicoherentDerivedModulePullbackCompIso (representedSpaceMap B S hS g₂) t).app G ≪≫
      eqToIso (congrArg (fun k ↦ (pullQc k).obj G)
        ((congrArg (· ≫ t) hg₂.symm).trans (Category.assoc _ _ _)))
  -- `t ∘ t₂` is an étale chart
  have hqét : IsEtale B S hS (w ≫ q).hom :=
    isEtale_comp B S hS hwét (isEtale_comp B S hS h₂ét hét)
  have hqsurj : IsSurjective B S hS (w ≫ q).hom :=
    isSurjective_comp B S hS (isSurjective_of_isIso B S hS eW.hom)
      (isSurjective_comp B S hS (isSurjective_of_isPullback B S hS sq htsurj) htsurj)
  have h₃ : FourierMukai.AlgebraicSpace.DplusCoh (representedSpace W)
    ((pullQc (w ≫ q)).obj G).obj :=
    FourierMukai.Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso e')
      (FourierMukai.AlgebraicSpace.dplusCoh_pull_of_isFlat w (isFlat_of_isEtale B S hS hwét) hWN
        (FourierMukai.AlgebraicSpace.dplusCoh_pull_of_isFlat (selfFibreFst t)
          (isFlat_of_isEtale B S hS h₁ét) hV'N.2.2 hct))
  exact FourierMukai.AlgebraicSpace.dplusCoh_of_pull_chart Y'
    ⟨CostructuredArrow.mk (w ≫ q).hom, presheaf_etale_of_isEtale B S hS hqét⟩ hqsurj hY'N.2.2
    G.property h₃

/-- **GL26 Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`), over algebraic spaces: for a
separated morphism of finite presentation `f : Y ⟶ X` of Noetherian algebraic spaces and any
compactification `c` of `f`, `f^! = Lj^*p^×` maps `D^+_coh(X)` into `D^+_coh(Y)` (used by GL26
Lemma 8.5, `Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek`).

By Lemma 5.14 (`dplusQc_upperShriek`), `f^!E ∈ D^+_qc(Y)`, so it suffices that its cohomology
sheaves are coherent.  Let `s : U ⟶ X` be an affine étale chart, surjective, and
`Y' = Y ×_X U` with projections `s'` to `Y` and `f'` to `U`.  Then `Ls^*E ∈ D^+_coh(U)` because
`s` is flat (Stacks 07UB), `Ls'^*f^!E ≅ f'^!Ls^*E` (Lemma 2.23,
`isIso_shriekBaseChange_app_of_isEtale`) is in `D^+_coh(Y')`
(`dplusCoh_upperShriek_obj_of_isAffine`), and coherence descends along `s'`, which is étale and
surjective (Stacks 07UB, `dplusCoh_of_pull_of_isEtale_of_isSurjective`).

Source statement: Let $f\colon Y\to X$ be a separated finitely presented morphism of Noetherian
algebraic spaces. Then $f^! D^+_{\operatorname{coh}}(X)\subseteq D^+_{\operatorname{coh}}(Y)$. -/
@[paper GL26 "lem:upper_shriek_coherent_cohomology"]
theorem dplusCoh_upperShriek_obj {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom hZ f) (c : Compactification f) (E : (Dqc X).FullSubcategory)
    (hE : AlgebraicSpace.DplusCoh X E.obj) :
    AlgebraicSpace.DplusCoh Y ((upperShriek c hf.noetherian_target.1
      hf.noetherian_target.2.1).obj E).obj := by
  have hXN : IsNoetherian B S hS hZ X.1 := hf.noetherian_target
  have hYN : IsNoetherian B S hS hZ Y.1 := hf.noetherian_source
  -- `f^!E ∈ D^+_qc(Y)`, so that only the coherence of the cohomology sheaves is left
  have hb := (dplusQc_upperShriek c hXN E ⟨hE.1, E.property⟩).1
  obtain ⟨Us, hUsurj, hUaff, hUN0, hUN, hsqa⟩ := exists_noetherian_chart hZ X hXN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj Us)) :=
    hUaff
  have : IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj Us)) :=
    hUN0
  let s := chartToSpace B S hS X Us
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X Us
  have hsf : IsFlat B S hS s.hom := isFlat_of_isEtale B S hS hsét
  have sq := IsPullback.of_hasPullback f s
  let cB := compactificationBaseChange sq c
  let F := (pullQc s).obj E
  have hF : FourierMukai.AlgebraicSpace.DplusCoh (chartSpace B S hS X Us) F.obj :=
    FourierMukai.AlgebraicSpace.dplusCoh_pull_of_isFlat
      s hsf hUN.2.2 hE
  have h23 := isIso_shriekBaseChange_app_of_isEtale sq c hXN hUN hsf hsét hsqa E ⟨hE.1, E.property⟩
  -- `Y' = Y ×_X U` is Noetherian and `f' : Y' ⟶ U` is locally of finite type
  have hsnd : IsQcqsHom hZ (pullback.snd f s) :=
    isQcqsHom_of_isPullback sq hf.isQcqsHom hUN.1 hUN.2.1
  have hfLFT : IsLocallyOfFiniteType B S hS f.hom :=
    isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.finitePresentation.1
  have hsndLFT : IsLocallyOfFiniteType B S hS (pullback.snd f s).hom := by
    have := isLocallyOfFiniteType_isStableUnderBaseChange B S hS
    exact MorphismProperty.of_isPullback (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (φ : F ⟶ G) =>
      IsLocallyOfFiniteType B S hS φ.hom) sq hfLFT
  have hY'N : IsNoetherian B S hS hZ (pullback f s).1 :=
    ⟨hsnd.srcQc, hsnd.srcQs, isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (pullback f s).2
      (chartSpace B S hS X Us).2 (pullback.snd f s).hom hsndLFT hUN.2.2⟩
  -- `Ls'^*f^!E ≅ f'^!Ls^*E ∈ D^+_coh(Y')`
  have h1 := dplusCoh_upperShriek_obj_of_isAffine hZ (f' := pullback.snd f s) hUN hY'N hsndLFT cB F
    hF
  have h2 : FourierMukai.AlgebraicSpace.DplusCoh (pullback f s)
      ((pullQc (pullback.fst f s)).obj ((upperShriek c hXN.1 hXN.2.1).obj E)).obj :=
    FourierMukai.Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso
      (@asIso _ _ _ _ ((shriekBaseChange sq c hXN hUN hsf).app E) h23).symm) h1
  -- coherence descends along `s'`, étale and surjective
  exact ⟨hb, (dplusCoh_of_pull_of_isEtale_of_isSurjective hZ (pullback.fst f s)
    (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét)
    (isSurjective_of_isPullback B S hS sq.flip hUsurj) hY'N hYN _ h2).2⟩

end FourierMukai.Duality
