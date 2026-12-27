/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.QuasiAffineSeparated
public import FourierMukai.Duality.Nagata
public import FourierMukai.Duality.Projective
public import FourierMukai.Duality.RepresentedShriek
public import FourierMukai.Duality.ShriekBounded
public import FourierMukai.RelativelyPerfect.EtaleLocality
public import FourierMukai.RelativelyQuasiPerfect.DualQuasiPerfect

/-!
# GL26 Lemma 5.15 over algebraic spaces: `f^!` preserves `D^+_coh`

Guisado Villalgordo–Lank (GL26), **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`): for
`f : Y ⟶ X` a separated morphism of finite presentation between Noetherian algebraic spaces,
`f^! D^+_coh(X) ⊆ D^+_coh(Y)`.

`dplusCoh_upperShriek_obj` proves it for every compactification `c` of `f` (`f^! = Lj^*p^×`) and
`E ∈ D^+_coh(X)`, `f^!E ∈ D^+_coh(Y)`, with `D^+_coh` stated through the cohomology sheaves
(`AlgebraicSpace.DplusCoh`).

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

## Main definitions

* `Compactification.precomp`, `upperShriekPrecompIso`: `(f ∘ w)^! ≅ Lw^*f^!` for an open
  immersion `w`.

## Main results

* `exists_affine_surjective_chart`: An affine étale chart surjective on points.
* `isNoetherian_of_isPullback_of_isEtale`: an étale base change of Noetherian algebraic spaces is
  Noetherian.
* `exists_noetherian_chart`: Chart data.
* `dplusCoh_of_pull_of_isEtale_of_isSurjective`: `D^+_coh` descends along étale surjective morphisms
  of Noetherian algebraic spaces.
* `nonempty_compactification_p_comp_j`: The third compactification in the data defining `ρ`: for
  compactifications `c₁` of `f` and `c₂` of `g` with quasi-compact and quasi-separated targets,
  `p₁ ∘ j₂` has a compactification.
* `exists_compactification_dplusCoh_upperShriek_upperShriek`: `t^!f'^!` on an affine étale chart.
* `exists_representedSpace_iso_selfFibre`: `V ×_{Y'} V` is a scheme for an affine étale chart
  `t : V ⟶ Y'` that is quasi-affine.
* `nonempty_pullQc_selfFibreFst_upperShriek_iso`: `Lt₁^*t^!G ≅ L(t ∘ t₂)^*G` on that scheme.
* `dplusCoh_upperShriek_obj_of_isAffine`: `f'^!` preserves `D^+_coh` over an affine base.
* `dplusCoh_upperShriek_obj`: GL26 Lemma 5.15
  (`lem:upper_shriek_coherent_cohomology`).

## References

* [GL26] Lemma 5.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H6, 07UB, 0AU1, 0E6E, 0F4D, 0FWI.
-/

@[expose] public noncomputable section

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

/-- An étale base change `Y₁ = T ×_Z Y` of a Noetherian algebraic space `Y` along `T ⟶ Z`, with `T`
and `Z` Noetherian, is Noetherian. -/
theorem isNoetherian_of_isPullback_of_isEtale
    {T Y Y₁ Z : AlgebraicSpaces B S hS} {v₁ : Y₁ ⟶ T} {θY : Y₁ ⟶ Y} {θ : T ⟶ Z} {v : Y ⟶ Z}
    (sqv : IsPullback v₁ θY θ v) (hθ : IsEtale B S hS θ.hom)
    (hTN : IsNoetherian B S hS B.contains_terminal T.1) (hZN :
      IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) :
    IsNoetherian B S hS B.contains_terminal Y₁.1 :=
  ⟨isQuasiCompactSpace_of_isPullback B.contains_terminal sqv hTN.1 hZN.2.1 hYN.1,
    isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sqv hTN.2.1 hYN.2.1,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS Y₁.2 Y.2 θY.hom
      (isLocallyOfFiniteType_of_isEtale' B S hS θY.hom
        (isEtale_of_isPullback B S hS _ _ _ _ sqv hθ)) hYN.2.2⟩

/-- **Chart data**: a Noetherian algebraic space has an étale chart, surjective on points, by an
affine Noetherian scheme; the chart map is quasi-affine. -/
theorem exists_noetherian_chart (X : AlgebraicSpaces B S hS)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) :
    ∃ U : SmallEtale B S hS X.1, IsSurjective B S hS U.1.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsNoetherian B S hS B.contains_terminal (chartSpace B S hS X U).1 ∧
      AlgebraicSpace.IsQuasiAffineHom (chartToSpace B S hS X U) := by
  obtain ⟨U, hsurj, haff⟩ := exists_affine_surjective_chart X hXN.1
  have hLN : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
      X.2).1 hXN.2.2 U.1.left U.1.hom U.2
  have := haff
  have := hLN
  have hN : IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) := {}
  refine ⟨U, hsurj, haff, hN, ⟨isQuasiCompactSpace_yoneda_obj B S hS
      (inferInstanceAs (CompactSpace ((BigFppfOver.toScheme B S hS).obj U.1.left))),
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS B.contains_terminal _).2
      (inferInstanceAs (QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U.1.left))),
    hasEtaleLocalProperty_of_representable B S hS _ _ U.1.left (Iso.refl _) hLN⟩,
    AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hXN.2.1 U.1.left inferInstance _⟩

/-- **Stacks 07UB for `D^+_coh` along an étale surjective morphism of Noetherian algebraic spaces**:
for `f : V ⟶ Y` étale and surjective and `E ∈ D_qc(Y)`, if `Lf^*E ∈ D^+_coh(V)` then
`E ∈ D^+_coh(Y)`. -/
theorem dplusCoh_of_pull_of_isEtale_of_isSurjective {V Y : AlgebraicSpaces B S hS} (f : V ⟶ Y)
    (hf : IsEtale B S hS f.hom) (hsurj : IsSurjective B S hS f.hom)
    (hVN : IsNoetherian B S hS B.contains_terminal V.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (E : (Dqc Y).FullSubcategory) (h : AlgebraicSpace.DplusCoh V ((pullQc f).obj E).obj) :
    AlgebraicSpace.DplusCoh Y E.obj := by
  obtain ⟨U, hUsurj, -, -, hUN, -⟩ := exists_noetherian_chart V hVN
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
    (hXqs : IsQuasiSeparatedSpace X) :
    Nonempty (Compactification (c₁.p ≫ c₂.j)) := by
  have h₂ := qcqs_compactification_space c₂ hXqc hXqs
  have hj₂sep : IsSeparated B S hS c₂.j.hom :=
    isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS c₂.isOpenImmersion_j)
  have hj₂ft : IsFiniteType B S hS c₂.j.hom :=
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _
        (isEtale_of_isOpenImmersion B S hS c₂.isOpenImmersion_j),
      isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal c₂.space.2 h₂.2 hYqc
        c₂.j.hom⟩
  exact nonempty_compactification (c₁.p ≫ c₂.j) h₂.1 h₂.2
    (isSeparated_comp B S hS c₁.p.hom c₂.j.hom c₁.isProper_p.1 hj₂sep)
    (isFiniteType_comp B S hS c₁.space.2 Y.2 c₂.space.2 c₁.p.hom c₂.j.hom c₁.isProper_p.2.1 hj₂ft)

/-- **`(f' ∘ t)^!` on an affine étale chart**: for `f' : Y' ⟶ h_{T_U}` locally of finite type from a
Noetherian space to an affine Noetherian scheme, a compactification `cB` of `f'`,
`F ∈ D^+_coh(h_{T_U})` and an affine étale chart `t : V ⟶ Y'` with `V` Noetherian, there is a
compactification of `t` with `t^!f'^!F ∈ D^+_coh(V)`: `t^!f'^!F ≅ (f' ∘ t)^!F` (`ρ`, Lemma 2.21 case
(4)), and `f' ∘ t` is a morphism of finite type between affine Noetherian schemes, for which
`exists_compactification_dplusCoh_upperShriek` (Stacks 0AU1) and the independence of the
compactification apply. -/
theorem exists_compactification_dplusCoh_upperShriek_upperShriek {Y' : AlgebraicSpaces B S hS}
    {TU : BigFppfOver B S hS} {f' : Y' ⟶ representedSpace TU}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj TU)]
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj TU)]
    (hUN : IsNoetherian B S hS B.contains_terminal (representedSpace TU).1)
    (hY'N : IsNoetherian B S hS B.contains_terminal Y'.1)
    (hft : IsLocallyOfFiniteType B S hS f'.hom) (cB : Compactification f')
    (F : (AlgebraicSpace.Dqc (representedSpace TU)).FullSubcategory)
    (hF : FourierMukai.AlgebraicSpace.DplusCoh (representedSpace TU) F.obj)
    (Ut : SmallEtale B S hS Y'.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Ut.1.left)]
    (hVN : IsNoetherian B S hS B.contains_terminal (chartSpace B S hS Y' Ut).1) :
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
      isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y'.2 hY'N.2.1 hVN.1 tV.hom⟩
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) := by
    have h := isLocallyOfFiniteType_comp' B S hS tV.hom f'.hom Y'.2 (representedSpace TU).2
      htft.1 hft
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← hg] at h
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 h
  -- `t^!` through a Nagata compactification, `ρ(t, f')`
  let ct := (nonempty_compactification tV hY'N.1 hY'N.2.1 htsep htft).some
  let c₃ := (nonempty_compactification_p_comp_j ct cB hY'N.1 hUN.1 hUN.2.1).some
  let D : RhoData tV f' := ⟨ct, cB, c₃⟩
  have hρ := isIso_rho_app_of_dplusQc D hUN hY'N F ⟨hF.1, F.property⟩
  -- a compactification of `f' ∘ t` along which `D^+_coh` is preserved
  obtain ⟨c'', hc''⟩ : ∃ c : Compactification (tV ≫ f'),
      DplusCoh (chartSpace B S hS Y' Ut) ((upperShriek c hUN.1 hUN.2.1).obj F).obj := by
    rw [← hg]
    exact exists_compactification_dplusCoh_upperShriek g hUN.1 hUN.2.1 F hF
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
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    upperShriek (c.precomp w hw hg) hXqc hXqs ≅ upperShriek c hXqc hXqs ⋙ pullQc w :=
  Functor.isoWhiskerLeft (upperTimes c.p (c.isQcqsHom_p hXqc hXqs))
      (quasicoherentDerivedModulePullbackCompIso w c.j).symm ≪≫
    (Functor.associator _ _ _).symm

/-- For an affine étale chart `t : V ⟶ Y'` that is quasi-affine, `V ×_{Y'} V` is represented by an
object `W` of the site, and its second projection by an étale separated morphism `W ⟶ V`. -/
theorem exists_representedSpace_iso_selfFibre {Y' : AlgebraicSpaces B S hS}
    (Ut : SmallEtale B S hS Y'.1) (haff : IsAffine ((BigFppfOver.toScheme B S hS).obj Ut.1.left))
    (hqa : AlgebraicSpace.IsQuasiAffineHom (chartToSpace B S hS Y' Ut))
    (hqc : IsQuasiCompactSpace B S hS (selfFibreSquare B S hS (chartToSpace B S hS Y' Ut)).1) :
    ∃ (W : BigFppfOver B S hS)
      (w : representedSpace W ⟶ selfFibreSquare B S hS (chartToSpace B S hS Y' Ut))
      (g₂ : W ⟶ Ut.1.left), IsIso w.hom ∧
        w ≫ selfFibreSnd B S hS (chartToSpace B S hS Y' Ut) = representedSpaceMap B S hS g₂ ∧
        CompactSpace ((BigFppfOver.toScheme B S hS).obj W) ∧
        Etale ((BigFppfOver.toScheme B S hS).map g₂) ∧
        AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g₂) := by
  have sq := isPullback_selfFibreSquare B S hS (chartToSpace B S hS Y' Ut)
  obtain ⟨W, -, ⟨eW⟩⟩ := hqa ⟨Ut.1.left, haff⟩ (chartToSpace B S hS Y' Ut).hom
  let w : representedSpace W ⟶ selfFibreSquare B S hS (chartToSpace B S hS Y' Ut) :=
    ObjectProperty.homMk eW.hom
  let g₂ : W ⟶ Ut.1.left :=
    yoneda.preimage (w ≫ selfFibreSnd B S hS (chartToSpace B S hS Y' Ut)).hom
  have hg₂ : yoneda.map g₂ = (w ≫ selfFibreSnd B S hS (chartToSpace B S hS Y' Ut)).hom :=
    yoneda.map_preimage _
  refine ⟨W, w, g₂, inferInstanceAs (IsIso eW.hom), ObjectProperty.hom_ext _ hg₂.symm,
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      (isQuasiCompactSpace_of_iso B S hS eW.symm hqc), ?_, ?_⟩
  · refine (presheaf_yoneda_map_iff B S hS inferInstance g₂).1
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 ?_)
    rw [hg₂]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS eW.hom)
      (isEtale_of_isPullback B S hS _ _ _ _ sq (isEtale_chartToSpace B S hS Y' Ut))
  · have hqa₂ : AlgebraicSpace.IsQuasiAffineHom (selfFibreSnd B S hS (chartToSpace B S hS Y' Ut)) :=
      AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS sq) hqa
    rw [← isSeparated_yoneda_map_iff B S hS g₂, hg₂]
    exact isSeparated_comp B S hS _ _ (isSeparated_of_isImmersion B S hS
      (isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS eW.hom)))
      hqa₂.isSeparated

/-- For an étale quasi-affine chart `t : V ⟶ Y'`, the projections `t₁, t₂` of `V ×_{Y'} V` and an
isomorphism `w : W ⟶ V ×_{Y'} V` from a scheme, `Lw^*Lt₁^*t^!G ≅ L(t ∘ t₂ ∘ w)^*G` for
`G ∈ D^+_qc(Y')`: both are `Lw^*t₂^!Lt^*G`, by base change along `t` (Lemma 2.23) and since `t₂ ∘ w`
is an étale morphism of schemes ([Stacks, Tag 0FWI]). -/
theorem nonempty_pullQc_selfFibreFst_upperShriek_iso {Y' : AlgebraicSpaces B S hS}
    {Ut : SmallEtale B S hS Y'.1} [IsNoetherian ((BigFppfOver.toScheme B S hS).obj Ut.1.left)]
    (hY'N : IsNoetherian B S hS B.contains_terminal Y'.1)
    (hVN : IsNoetherian B S hS B.contains_terminal (chartSpace B S hS Y' Ut).1)
    (hqa : AlgebraicSpace.IsQuasiAffineHom (chartToSpace B S hS Y' Ut))
    (ct : Compactification (chartToSpace B S hS Y' Ut)) {W : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj W)]
    {w : representedSpace W ⟶ selfFibreSquare B S hS (chartToSpace B S hS Y' Ut)} (hw : IsIso w.hom)
    {g₂ : W ⟶ Ut.1.left} [Etale ((BigFppfOver.toScheme B S hS).map g₂)]
    [AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g₂)]
    (hg₂ : w ≫ selfFibreSnd B S hS (chartToSpace B S hS Y' Ut) = representedSpaceMap B S hS g₂)
    {G : (Dqc Y').FullSubcategory} (hG : DplusQc Y' G.obj) :
    Nonempty ((pullQc w).obj ((pullQc (selfFibreFst B S hS (chartToSpace B S hS Y' Ut))).obj
        ((upperShriek ct hY'N.1 hY'N.2.1).obj G)) ≅
      (pullQc (w ≫ selfFibreSnd B S hS (chartToSpace B S hS Y' Ut) ≫ chartToSpace B S hS Y' Ut)).obj
        G) := by
  let t := chartToSpace B S hS Y' Ut
  have hét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS Y' Ut
  have hwo : IsOpenImmersion B S hS w.hom := isOpenImmersion_of_isIso B S hS w.hom
  have sq := isPullback_selfFibreSquare B S hS t
  have h23 := isIso_shriekBaseChange_app_of_isEtale sq ct hY'N hVN (isFlat_of_isEtale B S hS hét)
    hét hqa G hG
  obtain ⟨e⟩ := nonempty_upperShriek_representedSpaceMap_iso_pullQc g₂ hVN
    ((compactificationBaseChange sq ct).precomp w hwo hg₂) ((pullQc t).obj G)
    ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale t hét _ hG.1,
      ((pullQc t).obj G).property⟩
  exact ⟨(pullQc w).mapIso (@asIso _ _ _ _
        ((shriekBaseChange sq ct hY'N hVN (isFlat_of_isEtale B S hS hét)).app G) h23) ≪≫
      (upperShriekPrecompIso (compactificationBaseChange sq ct) w hwo hg₂ hVN.1
        hVN.2.1).symm.app _ ≪≫
      e ≪≫ (quasicoherentDerivedModulePullbackCompIso (representedSpaceMap B S hS g₂) t).app G ≪≫
      eqToIso (congrArg (fun k ↦ (pullQc k).obj G)
        ((congrArg (· ≫ t) hg₂.symm).trans (Category.assoc _ _ _)))⟩

/-- **`f'^!` preserves `D^+_coh` over an affine base**: for `f' : Y' ⟶ h_{T_U}` locally of finite
type from a Noetherian space to an affine Noetherian scheme and a compactification `cB` of `f'`,
`f'^!F ∈ D^+_coh(Y')` for `F ∈ D^+_coh(h_{T_U})`.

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
    (hUN : IsNoetherian B S hS B.contains_terminal (representedSpace TU).1)
    (hY'N : IsNoetherian B S hS B.contains_terminal Y'.1)
    (hft : IsLocallyOfFiniteType B S hS f'.hom) (cB : Compactification f')
    (F : (AlgebraicSpace.Dqc (representedSpace TU)).FullSubcategory)
    (hF : FourierMukai.AlgebraicSpace.DplusCoh (representedSpace TU) F.obj) :
    FourierMukai.AlgebraicSpace.DplusCoh Y' ((upperShriek cB hUN.1 hUN.2.1).obj F).obj := by
  obtain ⟨Ut, htsurj, htaff, _, hVN, htqa⟩ := exists_noetherian_chart Y' hY'N
  have := htaff
  let t := chartToSpace B S hS Y' Ut
  have hét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS Y' Ut
  let G := (upperShriek cB hUN.1 hUN.2.1).obj F
  have hG : DplusQc Y' G.obj := dplusQc_upperShriek cB hUN F ⟨hF.1, F.property⟩
  obtain ⟨ct, hct⟩ :=
    exists_compactification_dplusCoh_upperShriek_upperShriek hUN hY'N hft cB F hF Ut hVN
  -- the projections of `V' = V ×_{Y'} V`
  have sq := isPullback_selfFibreSquare B S hS t
  have hV'N := isNoetherian_of_isPullback_of_isEtale sq hét hVN hY'N hVN
  -- `V'` is a scheme `W`, because `t` is quasi-affine and `V` is affine; `g₂ : W ⟶ V` is `t₂`
  obtain ⟨W, w, g₂, hw, hg₂, _, _, _⟩ :=
    exists_representedSpace_iso_selfFibre Ut htaff htqa hV'N.1
  have hwét : IsEtale B S hS w.hom := isEtale_of_isIso B S hS w.hom
  have hWN := isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (representedSpace W).2
    (selfFibreSquare B S hS t).2 w.hom (isLocallyOfFiniteType_of_isEtale' B S hS _ hwét) hV'N.2.2
  -- `Lw^*Lt₁^*t^!f'^!F ≅ L(t ∘ t₂ ∘ w)^*f'^!F`
  obtain ⟨e⟩ := nonempty_pullQc_selfFibreFst_upperShriek_iso hY'N hVN htqa ct hw hg₂ hG
  -- `t ∘ t₂` is an étale chart
  have hqét : IsEtale B S hS (w ≫ selfFibreSnd B S hS t ≫ t).hom :=
    isEtale_comp B S hS hwét (isEtale_comp B S hS (isEtale_selfFibreSnd B S hS t hét) hét)
  have hqsurj : IsSurjective B S hS (w ≫ selfFibreSnd B S hS t ≫ t).hom :=
    isSurjective_comp B S hS (isSurjective_of_isIso B S hS w.hom)
      (isSurjective_comp B S hS (isSurjective_of_isPullback B S hS sq htsurj) htsurj)
  exact dplusCoh_of_pull_chart Y'
    ⟨CostructuredArrow.mk (w ≫ selfFibreSnd B S hS t ≫ t).hom,
      presheaf_etale_of_isEtale B S hS hqét⟩
    hqsurj hY'N.2.2 G.property (Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso e)
      (dplusCoh_pull_of_isFlat w (isFlat_of_isEtale B S hS hwét) hWN
        (dplusCoh_pull_of_isFlat (selfFibreFst B S hS t)
          (isFlat_of_isEtale B S hS (isEtale_selfFibreFst B S hS t hét)) hV'N.2.2 hct)))

/-- **GL26 Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`), over algebraic spaces: for a
separated morphism of finite presentation `f : Y ⟶ X` of Noetherian algebraic spaces and any
compactification `c` of `f`, `f^! = Lj^*p^×` maps `D^+_coh(X)` into `D^+_coh(Y)`.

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
    (hf : IsNoethSepFpHom f) (c : Compactification f) (E : (Dqc X).FullSubcategory)
    (hE : AlgebraicSpace.DplusCoh X E.obj) :
    AlgebraicSpace.DplusCoh Y ((upperShriek c hf.noetherian_target.1
      hf.noetherian_target.2.1).obj E).obj := by
  have hXN : IsNoetherian B S hS B.contains_terminal X.1 := hf.noetherian_target
  have hYN : IsNoetherian B S hS B.contains_terminal Y.1 := hf.noetherian_source
  obtain ⟨Us, hUsurj, hUaff, hUN0, hUN, hsqa⟩ := exists_noetherian_chart X hXN
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj Us)) :=
    hUaff
  have : IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj Us)) :=
    hUN0
  let s := chartToSpace B S hS X Us
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X Us
  have hsf : IsFlat B S hS s.hom := isFlat_of_isEtale B S hS hsét
  have sq := IsPullback.of_hasPullback f s
  have h23 := isIso_shriekBaseChange_app_of_isEtale sq c hXN hUN hsf hsét hsqa E ⟨hE.1, E.property⟩
  -- `Y' = Y ×_X U` is Noetherian and `f' : Y' ⟶ U` is locally of finite type
  have hY'N := isNoetherian_of_isPullback_of_isEtale sq.flip hsét hUN hXN hYN
  have hsndLFT : IsLocallyOfFiniteType B S hS (pullback.snd f s).hom :=
    (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.finitePresentation.1)
  -- `Ls'^*f^!E ≅ f'^!Ls^*E ∈ D^+_coh(Y')`
  have h : DplusCoh (pullback f s)
      ((pullQc (pullback.fst f s)).obj ((upperShriek c hXN.1 hXN.2.1).obj E)).obj :=
    Reflexivity.dplusCoh_of_iso ((ObjectProperty.ι _).mapIso
      (@asIso _ _ _ _ ((shriekBaseChange sq c hXN hUN hsf).app E) h23).symm)
      (dplusCoh_upperShriek_obj_of_isAffine hUN hY'N hsndLFT
        (compactificationBaseChange sq c) _ (dplusCoh_pull_of_isFlat s hsf hUN.2.2 hE))
  -- coherence descends along `s'`, étale and surjective
  exact ⟨(dplusQc_upperShriek c hXN E ⟨hE.1, E.property⟩).1,
    (dplusCoh_of_pull_of_isEtale_of_isSurjective (pullback.fst f s)
      (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét)
      (isSurjective_of_isPullback B S hS sq.flip hUsurj) hY'N hYN _ h).2⟩

end FourierMukai.Duality
