/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Schemes.PullbackFromSpecStalk
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.DenseImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Factorization
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Localization
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalFunctor
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.OpenQuotient
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PhantomCriterion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SmallerSupport
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SquareGluing
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SupportedRestriction
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ConeSupport
import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.DualSupport
import TriangulatedCategories.VerdierLocalization.RetractClosure

/-!
# Full faithfulness of `Φ^T_f` over an affine base from the local rings at the points of `T`

Let `R` be a Noetherian ring, `X = Spec R`, `f : Y ⟶ X` a proper morphism from an algebraic space
with `𝒪_X ≅ Rf_*𝒪_Y`, and `T` a closed subset of `X`.  If for every `𝔭 ∈ T` the functor `Φ^{𝔭}` of
the base change of `f` to `Spec R_𝔭` is fully faithful, then `Φ^T_f` is fully faithful.

## Main results

* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_quotientPushLocal`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 4.13.

## Tags

Verdier quotient, derived direct image, Noetherian induction, localization at a prime
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform BigFppfOver

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Points of an affine scheme -/

/-- A nonempty closed subset of a quasi-sober space contains a point that is a specialization of no
other point of it: the generic point of an irreducible component. -/
private theorem exists_mem_forall_specializes {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {T : Set X} (hT : IsClosed T) (hne : T.Nonempty) : ∃ x ∈ T, ∀ y ∈ T, y ⤳ x → x ⤳ y := by
  have := hT.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨t, ht⟩ := hne
  obtain ⟨x, hx⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := (⟨t, ht⟩ : T)))
    isClosed_irreducibleComponent
  refine ⟨x, x.2, fun y hy h ↦ ?_⟩
  have h' : (⟨y, hy⟩ : T) ⤳ x := Topology.IsInducing.subtypeVal.specializes_iff.1 h
  have hsub : irreducibleComponent (⟨t, ht⟩ : T) ⊆ closure {⟨y, hy⟩} := by
    rw [← hx.def]
    exact h'.closure_subset
  have := eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hsub
  have hm : (⟨y, hy⟩ : T) ∈ closure {x} := by
    rw [hx.def, ← this]
    exact subset_closure rfl
  exact Topology.IsInducing.subtypeVal.specializes_iff.2 (specializes_iff_mem_closure.2 hm)

section Points

variable {U : BigFppfOver B S hS} (p : (toScheme B S hS).obj U)

/-- The closed point of `Spec 𝒪_{U,p}` maps to `p`. -/
theorem ptsMap_stalkHom_stalkClosedPoint :
    ptsMap (stalkHom U p) (stalkClosedPoint p) = (pointsEquivScheme B S hS U).symm p := by
  refine (pointsEquivScheme_symm_map B S hS (stalkObjectHom U p) _).symm.trans (congrArg _ ?_)
  exact Scheme.fromSpecStalk_closedPoint

/-- Let `T` be a nonempty closed subset of a scheme `U`.  There is a point `p` of `T` such that the
preimage of `T` in `Spec 𝒪_{U,p}` is the closed point. -/
theorem exists_preimage_stalkHom_eq_singleton {T : Set (Pts (yonedaSpace B S hS U))}
    (hT : IsClosed T) (hne : T.Nonempty) :
    ∃ p, (pointsEquivScheme B S hS U).symm p ∈ T ∧
      ptsMap (stalkHom U p) ⁻¹' T = {stalkClosedPoint p} := by
  have hT' : IsClosed ((pointsEquivScheme B S hS U).symm ⁻¹' T) :=
    hT.preimage (schemePointsHomeomorph B S hS U).symm.continuous
  obtain ⟨p, hp, h⟩ := exists_mem_forall_specializes hT'
    (hne.preimage (pointsEquivScheme B S hS U).symm.surjective)
  refine ⟨p, hp, Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun z hz ↦ ?_⟩⟩
  · rw [Set.mem_preimage, ptsMap_stalkHom_stalkClosedPoint]
    exact hp
  · obtain ⟨y, rfl⟩ := (pointsEquivScheme B S hS (stalkObject U p)).symm.surjective z
    have hy : ptsMap (stalkHom U p) ((pointsEquivScheme B S hS _).symm y) =
        (pointsEquivScheme B S hS U).symm (((toScheme B S hS).obj U).fromSpecStalk p y) :=
      (pointsEquivScheme_symm_map B S hS (stalkObjectHom U p) y).symm
    rw [Set.mem_preimage, hy] at hz
    have hr : ((toScheme B S hS).obj U).fromSpecStalk p y ⤳ p := by
      have : ((toScheme B S hS).obj U).fromSpecStalk p y ∈
        Set.range (((toScheme B S hS).obj U).fromSpecStalk p) := ⟨y, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    refine congrArg _ ((((toScheme B S hS).obj U).fromSpecStalk p).isEmbedding.injective ?_)
    exact (hr.antisymm (h _ hz hr)).eq.trans Scheme.fromSpecStalk_closedPoint.symm

variable [IsAffine ((toScheme B S hS).obj U)]

/-- The spectrum of a local ring is affine. -/
instance isAffine_stalkObject : IsAffine ((toScheme B S hS).obj (stalkObject U p)) :=
  inferInstanceAs (IsAffine (Spec _))

/-- For a point `p` of `Spec R`, the ring of `Spec 𝒪_{U,p}` is the localization of `R` at a
multiplicative subset whose elements do not vanish at `p`. -/
theorem exists_isLocalization_stalkObjectHom :
    ∃ M : Submonoid Γ((toScheme B S hS).obj U, ⊤),
      (letI := (representedAffineCommRingCatHom B S hS (stalkObjectHom U p)).hom.toAlgebra;
        IsLocalization M Γ((toScheme B S hS).obj (stalkObject U p), ⊤)) ∧
      ∀ r ∈ M, (pointsEquivScheme B S hS U).symm p ∉ Affine.zeroLocusPoints U (Ideal.span {r}) := by
  obtain ⟨M, hM⟩ : ∃ M : Submonoid Γ((toScheme B S hS).obj U, ⊤),
      letI := (representedAffineCommRingCatHom B S hS (stalkObjectHom U p)).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj (stalkObject U p), ⊤) :=
    ⟨_, ((toScheme B S hS).obj U).isLocalization_appTop_fromSpecStalk p⟩
  refine ⟨M, hM, fun r hr h ↦ ?_⟩
  let := (representedAffineCommRingCatHom B S hS (stalkObjectHom U p)).hom.toAlgebra
  have hu : IsUnit ((representedAffineCommRingCatHom B S hS (stalkObjectHom U p)).hom r) :=
    hM.map_units _ ⟨r, hr⟩
  rw [← ptsMap_stalkHom_stalkClosedPoint] at h
  replace h := (Affine.preimage_zeroLocusPoints (stalkObjectHom U p) (Ideal.span {r})).le h
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top.2 hu] at h
  simp only [Affine.zeroLocusPoints, Submodule.top_coe, PrimeSpectrum.zeroLocus_univ] at h
  exact h

/-- For `t ∈ R`, the open subscheme `D(t)` of `Spec R`, as an object of the site. -/
theorem exists_isLocalizationAway_isOpenImmersion (t : Γ((toScheme B S hS).obj U, ⊤)) :
    ∃ (U' : BigFppfOver B S hS) (_ : IsAffine ((toScheme B S hS).obj U')) (g : U' ⟶ U),
      (letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra;
        IsLocalization.Away t Γ((toScheme B S hS).obj U', ⊤)) ∧
      IsOpenImmersion B S hS (representedSpaceMap B S hS g).hom := by
  let V := ((toScheme B S hS).obj U).basicOpen t
  exact ⟨openSiteObject B S hS U V, inferInstanceAs (IsAffine V.toScheme), openSiteObjectHom B S hS
    U V,
    Γ_restrict_isLocalization ((toScheme B S hS).obj U) t,
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance _
      (inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion V.ι))⟩

end Points

/-! ### Factorizations over a localization of the base -/

/-- `Lg^*0 = 0`. -/
private theorem pull_map_zero {X W : AlgebraicSpaces B S hS} (g : W ⟶ X) (A D : D B S hS X) :
    (pull g).map (0 : A ⟶ D) = 0 :=
  (pull g).map_zero A D

section Localization

variable {U U' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')] {g : U' ⟶ U} {Y Y' : AlgebraicSpaces B S hS}
  {f : Y ⟶ Affine.space U} {f' : Y' ⟶ Affine.space U'} {q : Y' ⟶ Y}

omit [IsAffine ((toScheme B S hS).obj U')] in
/-- Multiplication by a unit of `R` is an isomorphism on every object of `D(Y)`. -/
theorem isIso_mulNatTrans_app_of_isUnit (f : Y ⟶ Affine.space U)
    {r : Γ((toScheme B S hS).obj U, ⊤)} (hr : IsUnit r) (C : D B S hS Y) :
    IsIso ((mulNatTrans f r).app C) := by
  obtain ⟨v, rfl⟩ := hr
  refine ⟨(mulNatTrans f (v⁻¹ : Γ((toScheme B S hS).obj U, ⊤)ˣ)).app C, ?_, ?_⟩ <;>
    rw [← NatTrans.comp_app, ← mulNatTrans_mul] <;> simp [mulNatTrans_one]

/-- The derived pullback `Lq^*` along a base change is semilinear. -/
theorem pull_map_smul (w : q ≫ f = f' ≫ representedSpaceMap B S hS g) {A D : D B S hS Y}
    (r : Γ((toScheme B S hS).obj U, ⊤)) (φ : A ⟶ D) :
    letI := linear f
    letI := linear f'
    (pull q).map (r • φ) =
      (representedAffineCommRingCatHom B S hS g).hom r • (pull q).map φ :=
  ((pull q).map_comp _ _).trans
    (congrArg (· ≫ (pull q).map φ) (pull_map_mulNatTrans_app_of_comp_eq g f f' q w A r))

/-- Let `Y'` be the base change of `Y` to a localization `M⁻¹R` of `R`, let `φ : A ⟶ D` be a
morphism of bounded coherent complexes on `Y`, and suppose that `Lq^*φ` factors through `Lq^*E` with
`E` bounded coherent.  Then `r • φ` factors through `E` for some `r ∈ M`. -/
theorem exists_comp_eq_smul (hY : IsNoetherianSpace Y) (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A E D : D B S hS Y} (hA : DbCoh Y A)
    (hD : DbCoh Y D) (hE : DbCoh Y E) (φ : A ⟶ D) (a : (pull q).obj A ⟶ (pull q).obj E)
    (b : (pull q).obj E ⟶ (pull q).obj D) (hab : a ≫ b = (pull q).map φ) :
    letI := linear f
    ∃ r ∈ M, ∃ (a' : A ⟶ E) (b' : E ⟶ D), a' ≫ b' = r • φ := by
  let := linear f
  let := linear f'
  obtain ⟨v, hv, a₁, ha⟩ := exists_smul_eq_pull_map hY M hM sq (dminusCoh_of_dbCoh hY hA) hE.1.2
    hE.1.1.1 a
  obtain ⟨w, hw, b₁, hb⟩ := exists_smul_eq_pull_map hY M hM sq (dminusCoh_of_dbCoh hY hE) hD.1.2
    hD.1.1.1 b
  have h₀ : (pull q).map (a₁ ≫ b₁ - (v * w) • φ) = 0 := by
    rw [Functor.map_sub, pull_map_smul sq.w, Functor.map_comp, ← ha, ← hb, Linear.smul_comp,
      Linear.comp_smul, hab, smul_smul, map_mul, sub_self]
  obtain ⟨r, hr, h⟩ := exists_smul_eq_zero_of_pull_map_eq_zero hY M hM sq
    (dminusCoh_of_dbCoh hY hA) hD.1.2 hD.1.1.1 h₀
  refine ⟨r * (v * w), M.mul_mem hr (M.mul_mem hv hw), r • a₁, b₁, ?_⟩
  rw [Linear.smul_comp, mul_smul]
  exact sub_eq_zero.1 ((smul_sub _ _ _).symm.trans h)

end Localization

/-! ### The factorization over a neighbourhood of the generic point -/

section Affine

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ Affine.space U} (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
  (h : IsStructureUnitIso f) {T : Set (Pts (Affine.space U))} (hT : IsClosed T)

include hX hf in
/-- If the restriction of a bounded coherent complex `C` to the base change of `Y` to `Spec R_𝔭` has
direct image zero, then an element of `R ∖ 𝔭` is zero on `Rf_*C`. -/
private theorem exists_smul_id_push_eq_zero (p : (toScheme B S hS).obj U)
    {M : Submonoid Γ((toScheme B S hS).obj U, ⊤)}
    (hM : letI := (representedAffineCommRingCatHom B S hS (stalkObjectHom U p)).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj (stalkObject U p), ⊤))
    {C : AlgebraicSpace.D B S hS Y} (hC : DbCoh Y C)
    (hz : IsZero ((push (pullback.snd f (stalkHom U p))).obj
      ((pull (pullback.fst f (stalkHom U p))).obj C))) :
    letI := linear (𝟙 (Affine.space U))
    ∃ s ∈ M, s • 𝟙 ((push f).obj C) = 0 := by
  let := linear (𝟙 (Affine.space U))
  have := isIso_baseChangeMap f (stalkHom U p) (isQuasiCompact_of_isProper hf)
    (isQuasiSeparated_of_isProper hf) (.inr (isFlat_stalkHom U p)) hC.1.2
  have hC' : DbCoh _ ((push f).obj C) := BaseChange.dbCoh_push_of_isProper f hX hf hC
  exact exists_smul_eq_zero_of_pull_map_eq_zero (f := 𝟙 _) (f' := 𝟙 _) hX M hM
    (IsPullback.of_vert_isIso ⟨(Category.id_comp (stalkHom U p)).trans
      (Category.comp_id (stalkHom U p)).symm⟩)
    (dminusCoh_of_dbCoh hX hC') hC'.1.2 hC'.1.1.1 ((hz.of_iso
      (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f (stalkHom U p) _ _
        pullback.condition C))).eq_of_src _ _)

/-- If the direct image of a morphism is zero, then so is the direct image of its pullback along a
flat base change. -/
private lemma push_map_pull_map_eq_zero_of_dqc {X' X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsProperHom f) {l : X' ⟶ X} (hl : IsFlatHom l) {A D : AlgebraicSpace.D B S hS Y}
    (hA : Dqc Y A) {α : A ⟶ D} (hα : (push f).map α = 0) :
    (push (pullback.snd f l)).map ((pull (pullback.fst f l)).map α) = 0 := by
  have := isIso_baseChangeMap f l (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf)
    (.inr hl) hA
  have hn := baseChangeMap_naturality f l α
  rw [hα, pull_map_zero, zero_comp] at hn
  exact (cancel_epi _).1 (hn.symm.trans comp_zero.symm)

/-- An affine scheme whose space is Noetherian is Noetherian. -/
private lemma isNoetherian_toScheme_of_isNoetherianSpace
    (hX : IsNoetherianSpace (Affine.space U)) :
    AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj U) :=
  have : IsLocallyNoetherian ((toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS _ (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)
      (Affine.space U).2).1 hX.2.2 U (𝟙 _)
        ((isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_id B S hS _))
  {}

include h in
/-- Let `p ∈ T` be a point such that the preimage of `T` in `Spec R_𝔭` is the closed point, and
suppose that `Φ^{𝔭}` is fully faithful for the base change of `f` to `Spec R_𝔭`.  Let `α` be a
morphism of bounded coherent complexes supported over `T` with `Rf_*α = 0`.  There is `t ∈ R ∖ 𝔭`
such that `t • α` factors through a bounded coherent complex `C` with `t • 𝟙 = 0` on `Rf_*C`. -/
theorem exists_comp_eq_smul_of_quotientPushLocal {p : (toScheme B S hS).obj U}
    (hp : ptsMap (stalkHom U p) ⁻¹' T = {stalkClosedPoint p})
    (H : (quotientPushLocal f hX hf p).Full ∧ (quotientPushLocal f hX hf p).Faithful)
    {A D : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : A ⟶ D)
    (hα : (push f).map α.hom = 0) :
    letI := linear f
    letI := linear (𝟙 (Affine.space U))
    ∃ (t : Γ((toScheme B S hS).obj U, ⊤)) (C : _) (a : A.obj ⟶ C) (b : C ⟶ D.obj),
      (pointsEquivScheme B S hS U).symm p ∉ Affine.zeroLocusPoints U (Ideal.span {t}) ∧
      DbCoh Y C ∧ a ≫ b = t • α.hom ∧ t • 𝟙 ((push f).obj C) = 0 := by
  let := linear f
  let := linear (𝟙 (Affine.space U))
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  let l := stalkHom U p
  have hl : IsFlatHom l := isFlat_stalkHom U p
  let q := pullback.fst f l
  let p' := pullback.snd f l
  let P := supportedPull q (isFlatHom_fst (f := f) hl)
    (((preimage_ptsMap_fst_eq f l T).trans (congrArg (ptsMap p' ⁻¹' ·) hp)).subset)
  have hα' := push_map_pull_map_eq_zero_of_dqc hf hl A.property.1.1.2 hα
  obtain ⟨K, hK, a₀, b₀, h₀⟩ := (full_and_faithful_quotientPush_iff _ _
    (h.pullback_snd_stalkHom hf p) (isClosed_stalkClosedPoint p)).1 H _ _ (P.map α) hα'
  have := isNoetherian_toScheme_of_isNoetherianSpace hX
  have := essSurj_pullDbCoh_of_isPullback_stalkHom U p (IsPullback.of_hasPullback f l)
    (isFinitePresentation_of_isFiniteType B S hS Y.2 (Affine.space U).2 f.hom hX.2.2 hf.2.1
      (isQuasiSeparated_of_isProper hf))
  let C := (pullDbCoh q (isFlatHom_fst (f := f) hl)).objPreimage ⟨K.obj, K.property.1⟩
  let e : (pull q).obj C.obj ≅ K.obj := (ObjectProperty.ι _).mapIso
    ((pullDbCoh q (isFlatHom_fst (f := f) hl)).objObjPreimageIso ⟨K.obj, K.property.1⟩)
  obtain ⟨M, hM, hMp⟩ := exists_isLocalization_stalkObjectHom p
  obtain ⟨r, hr, a, b, hab⟩ := exists_comp_eq_smul hY M hM (IsPullback.of_hasPullback f l)
    A.property.1 D.property.1 C.property α.hom (a₀.hom ≫ e.inv) (e.hom ≫ b₀.hom)
    (by
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg (ObjectProperty.ι _).map h₀)
  obtain ⟨s, hs, hs'⟩ := exists_smul_id_push_eq_zero hX hf p hM C.property
    (hK.of_iso ((push p').mapIso e))
  refine ⟨s * r, C.obj, s • a, b, hMp _ (M.mul_mem hs hr), C.property, ?_, ?_⟩
  · rw [Linear.smul_comp, hab, smul_smul]
  · rw [mul_comm, mul_smul, hs', smul_zero]

include hf in
/-- If the image of `t` in `R'` is a unit and `t` is zero on `Rf_*C`, then the restriction of `C` to
the base change of `Y` to a flat `Spec R'` over `Spec R` has direct image zero. -/
private theorem isZero_push_pull_of_smul_id_push_eq_zero {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] {g : U' ⟶ U}
    (hg : IsFlatHom (representedSpaceMap B S hS g)) {t : Γ((toScheme B S hS).obj U, ⊤)}
    (ht : IsUnit ((representedAffineCommRingCatHom B S hS g).hom t))
    {C : AlgebraicSpace.D B S hS Y} (hC : DbCoh Y C)
    (hC₀ : letI := linear (𝟙 (Affine.space U)); t • 𝟙 ((push f).obj C) = 0) :
    IsZero ((push (pullback.snd f (representedSpaceMap B S hS g))).obj
      ((pull (pullback.fst f (representedSpaceMap B S hS g))).obj C)) := by
  let i := representedSpaceMap B S hS g
  let := linear (𝟙 (Affine.space U))
  let := linear (𝟙 (Affine.space U'))
  obtain ⟨v, hv⟩ := ht
  have hz : IsZero ((pull i).obj ((push f).obj C)) := by
    have hs := pull_map_smul (f := 𝟙 _) (f' := 𝟙 _) (q := i) (g := g)
      ((Category.comp_id _).trans (Category.id_comp _).symm) t (𝟙 ((push f).obj C))
    rw [hC₀, pull_map_zero, ← hv, CategoryTheory.Functor.map_id] at hs
    rw [IsZero.iff_id_eq_zero, ← one_smul Γ((toScheme B S hS).obj U', ⊤) (𝟙 _), ← v.inv_mul,
      mul_smul, ← hs, smul_zero]
  have := isIso_baseChangeMap f i (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf)
    (.inr hg) hC.1.2
  exact hz.of_iso (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f i _ _
    pullback.condition C)).symm

include hX hf hT in
/-- In the situation of `exists_comp_eq_smul_of_quotientPushLocal`, let `i : D(t) ⟶ X` be the
inclusion and `j : Y ×_X D(t) ⟶ Y` the projection.  Over `D(t)`, the morphism `α` factors through
the restriction of a bounded coherent complex `C₂` on `Y` that is supported over `T`, and `Rf_*C₂`
is supported in `T ∖ D(t)`. -/
theorem exists_supported_pull_comp_eq {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] {g : U' ⟶ U} {t : Γ((toScheme B S hS).obj U, ⊤)}
    (hg : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away t Γ((toScheme B S hS).obj U', ⊤))
    (hi : IsOpenImmersion B S hS (representedSpaceMap B S hS g).hom)
    {A D : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : A ⟶ D)
    {C : AlgebraicSpace.D B S hS Y}
    (hC : DbCoh Y C) (a : A.obj ⟶ C) (b : C ⟶ D.obj)
    (hab : letI := linear f; a ≫ b = t • α.hom)
    (hC₀ : letI := linear (𝟙 (Affine.space U)); t • 𝟙 ((push f).obj C) = 0) :
    ∃ (C₂ : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory)
      (a' : (pull (pullback.fst f (representedSpaceMap B S hS g))).obj A.obj ⟶
        (pull (pullback.fst f (representedSpaceMap B S hS g))).obj C₂.obj) (b' : _ ⟶ _),
      a' ≫ b' = (pull (pullback.fst f (representedSpaceMap B S hS g))).map α.hom ∧
      DbCohSupported (Affine.space U) (T ∩ (Set.range (ptsMap (representedSpaceMap B S hS g)))ᶜ)
        ((push f).obj C₂.obj) := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  let i := representedSpaceMap B S hS g
  let j := pullback.fst f i
  let := linear f
  let := linear (pullback.snd f i)
  have hi' := isEtale_of_isOpenImmersion B S hS hi
  have hfl : IsFlatHom i := isFlat_of_isEtale B S hS hi'
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hU' := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX U' ‹_› i hi'
  have hu : IsUnit ((representedAffineCommRingCatHom B S hS g).hom t) :=
    IsLocalization.Away.algebraMap_isUnit t
  have hz := isZero_push_pull_of_smul_id_push_eq_zero hf hfl hu hC hC₀
  obtain ⟨v, hv⟩ := hu
  let u : Γ((toScheme B S hS).obj U', ⊤) := ↑v⁻¹
  have ha : u • (pull j).map a ≫ (pull j).map b = (pull j).map α.hom := by
    rw [← Functor.map_comp, hab, pull_map_smul pullback.condition, ← hv, smul_smul, v.inv_mul,
      one_smul]
  obtain ⟨C', π, hC', h₀, h₁, -⟩ := exists_dbCohSupported_and_forall_exists_comp_eq hU'
    (BaseChange.isProperHom_snd hf) (hT.preimage (continuous_pointsMap B S hS i.hom))
    ((supportedPull j (isFlatHom_fst (f := f) hfl) (preimage_ptsMap_fst_eq f i T).subset).obj
      A).property (dbCoh_pull_of_isFlat j (isFlatHom_fst hfl) hC)
  obtain ⟨a', ha'⟩ := h₁ (u • (pull j).map a)
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_dbCohSupported_nonempty_pull_iso hY j
    (isOpenImmersion_of_isPullback B S hS (IsPullback.of_hasPullback f i).flip hi)
    (hT.preimage (continuous_pointsMap B S hS f.hom)) (E := C')
    (by rw [preimage_ptsMap_fst_eq f i T]; exact hC')
  refine ⟨⟨G, hG⟩, a' ≫ e.inv, e.hom ≫ π ≫ (pull j).map b, ?_,
    (supportedKernel_supportedPull_iff hX hf hi hT ⟨G, hG⟩).1 ((h₀ hz).of_iso ((push _).mapIso e))⟩
  rw [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% ha']
  exact (Linear.smul_comp (R := Γ((toScheme B S hS).obj U', ⊤)) _ _ _ _ _ _).trans ha

end Affine

/-! ### Complexes whose direct image is supported in a smaller subset -/

section Smaller

/-- If the images of `X` and `Y` under two additive functors which commute with the shift are
isomorphic, then so are those of `X ⊞ X[1]` and `Y ⊞ Y[1]`. -/
private noncomputable def mapBiprodShiftIso {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Preadditive C] [Preadditive D] [Preadditive E] [HasBinaryBiproducts C]
    [HasBinaryBiproducts D] [HasBinaryBiproducts E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (J : C ⥤ E) (P : D ⥤ E) [J.Additive] [P.Additive] [J.CommShift ℤ] [P.CommShift ℤ] {X : C}
    {Y : D} (e : J.obj X ≅ P.obj Y) : J.obj (X ⊞ X⟦(1 : ℤ)⟧) ≅ P.obj (Y ⊞ Y⟦(1 : ℤ)⟧) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts J
  have := preservesBinaryBiproducts_of_preservesBiproducts P
  J.mapBiprod _ _ ≪≫ biprod.mapIso e ((J.commShiftIso (1 : ℤ)).app X ≪≫
    (shiftFunctor E (1 : ℤ)).mapIso e ≪≫ ((P.commShiftIso (1 : ℤ)).app Y).symm) ≪≫
      (P.mapBiprod _ _).symm

/-- If the direct image of a morphism is zero, then so is its image under the functor of the
quotients. -/
private lemma quotientPush_map_map_eq_zero {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)} (hT : IsClosed T)
    {D D' : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} {β : D ⟶ D'}
    (hβ : (push f).map β.hom = 0) :
    (quotientPush f hX hf hT).map ((toSupportedQuotient f T).map β) = 0 := by
  have hn := (quotientPushIso f hX hf hT).hom.naturality β
  have h₀ : (supportedPush f hX hf hT).map β = 0 := ObjectProperty.hom_ext _ hβ
  rw [h₀, comp_zero] at hn
  exact (cancel_mono _).1 (hn.trans zero_comp.symm)

variable {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} {V : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj V)] {j : Affine.space V ⟶ X} {U : Subfunctor X.1}
  (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom) (hX : IsNoetherianSpace X)
  (hf : IsProperHom f) (h : IsStructureUnitIso f) {T' T : Set (Pts X)} (hT' : IsClosed T')
  (hT'U : T' ⊆ edsComplementPoints B S hS U) (hT : IsClosed T) (hT'T : T' ⊆ T)
  [(quotientPush f hX hf hT').Full]

include h hsq hT'U hX hf hT' hT hT'T

/-- Let `C` be a bounded coherent complex on `Y` supported over `T` such that `Rf_*C` is supported
in `T' ⊆ T`, and suppose that `Φ^{T'}_f` is full.  There is a morphism `e : A' ⟶ C ⊞ C⟦1⟧` such that
`A'` is supported over `T'` and `Rf_*e` is an isomorphism. -/
theorem exists_isIso_supportedPush_map {C : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory}
    (hC : DbCohSupported X T' ((push f).obj C.obj)) :
    ∃ (A' : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
      (e : (supportedInclusion (Set.preimage_mono hT'T)).obj A' ⟶ C ⊞ C⟦(1 : ℤ)⟧),
      IsIso ((supportedPush f hX hf hT).map e) := by
  let Φ' := quotientPush f hX hf hT'
  let Φ := quotientPush f hX hf hT
  let q' := toSupportedQuotient f T'
  let q := toSupportedQuotient f T
  let P := supportedPush f hX hf hT
  let J := supportedInclusion hT'T
  let i := quotientPushIso f hX hf hT
  let n : (DbCohSupported X T').FullSubcategory := ⟨(push f).obj C.obj, hC⟩
  obtain ⟨_, hd⟩ := isTriangulated_essImage_quotientPush_and_hasRetractDenseImage hX hf h hT'
  obtain ⟨A₁, ⟨θ₁⟩⟩ := ObjectProperty.IsRetractDense.prop_biprod_shift hd n
  have := Localization.essSurj q' (supportedKernel f T').trW
  let A := q'.objPreimage A₁
  let θ₂ : (supportedPush f hX hf hT').obj A ≅ n ⊞ n⟦(1 : ℤ)⟧ :=
    (quotientPushIso f hX hf hT').symm.app A ≪≫ Φ'.mapIso (q'.objObjPreimageIso A₁) ≪≫ θ₁
  let θ : P.obj ((supportedInclusion (Set.preimage_mono hT'T)).obj A) ≅ P.obj (C ⊞ C⟦(1 : ℤ)⟧) :=
    J.mapIso θ₂ ≪≫ mapBiprodShiftIso J P (Iso.refl _)
  obtain ⟨w, hw⟩ := fullFrom_quotientPush hsq hX hf hT' hT'U hT hT'T
    ((supportedInclusion (Set.preimage_mono hT'T)).obj A) A.property.2 _
      (i.hom.app _ ≫ θ.hom ≫ i.inv.app _)
  obtain ⟨A', σ, v, hσ, hv⟩ :=
    exists_trW_supportedKernel_map_comp_eq hsq hX hf hT' hT'U hT'T A (C ⊞ C⟦(1 : ℤ)⟧) w
  have h₁ : IsIso (q'.map σ) := Localization.inverts q' (supportedKernel f T').trW σ hσ
  have h₂ : IsIso (q.map ((supportedInclusion (Set.preimage_mono hT'T)).map σ)) :=
    (NatIso.isIso_map_iff (quotientInclusionIso f hT'T) σ).1
      (inferInstanceAs (IsIso ((quotientInclusion f hT'T).map (q'.map σ))))
  have h₃ : IsIso (Φ.map w) := hw ▸ inferInstance
  have h₄ : IsIso (Φ.map (q.map v)) := by
    rw [← hv, Φ.map_comp]
    infer_instance
  exact ⟨A', v, (NatIso.isIso_map_iff i v).1 h₄⟩

/-- In the situation of `exists_isIso_supportedPush_map`, let `i : W ⟶ X` be an étale morphism with
`T' = T ∖ |i|(|W|)`.  Then `C` has a morphism to a bounded coherent complex `E` supported over `T`
with `Rf_*E = 0` whose restriction to `Y ×_X W` has a retraction. -/
theorem exists_supportedKernel_and_retraction {W : AlgebraicSpaces B S hS} {i : W ⟶ X}
    (hi : IsEtale B S hS i.hom) (hiT : T ∩ (Set.range (ptsMap i))ᶜ = T')
    {C : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory}
    (hC : DbCohSupported X T' ((push f).obj C.obj)) :
    ∃ (E : _) (_ : supportedKernel f T E) (c : C ⟶ E)
      (r : (pull (pullback.fst f i)).obj E.obj ⟶ (pull (pullback.fst f i)).obj C.obj),
      (pull (pullback.fst f i)).map c.hom ≫ r = 𝟙 _ := by
  obtain ⟨A', e, he⟩ := exists_isIso_supportedPush_map hsq hX hf h hT' hT'U hT hT'T hC
  obtain ⟨E, c, d, hE⟩ := distinguished_cocone_triangle e
  let L := supportedPull (pullback.fst f i) (isFlatHom_fst (f := f) (isFlat_of_isEtale B S hS hi))
    (preimage_ptsMap_fst_eq f i T).subset
  have hE₀ : IsZero ((supportedPush f hX hf hT).obj E) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((supportedPush f hX hf hT).map_distinguished _ hE)).2 he
  have hA' : IsZero (L.obj ((supportedInclusion (Set.preimage_mono hT'T)).obj A')) := by
    refine IsZero.of_full_of_faithful_of_isZero (DbCohSupported _ _).ι _ ?_
    refine (isZero_pull_iff_supp_subset_compl_range (pullback.fst f i) ?_ _).2 ?_
    · exact isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback f i).flip hi
    · refine A'.property.2.trans ?_
      rintro y hy ⟨z, rfl⟩
      rw [← hiT] at hy
      exact hy.2 ⟨ptsMap (pullback.snd f i) z, by
        rw [← BaseChange.ptsMap_comp_apply, ← pullback.condition,
          BaseChange.ptsMap_comp_apply]⟩
  have : IsIso (L.map c) :=
    (Triangle.isZero₁_iff_isIso₂ _ (L.map_distinguished _ hE)).1 hA'
  refine ⟨E, (DbCohSupported X T).ι.map_isZero hE₀, biprod.inl ≫ c,
    (inv (L.map c) ≫ L.map biprod.fst).hom, ?_⟩
  have : L.map (biprod.inl ≫ c) ≫ inv (L.map c) ≫ L.map biprod.fst = 𝟙 _ := by
    rw [L.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← L.map_comp, biprod.inl_fst, L.map_id]
  exact congrArg (ObjectProperty.ι _).map this

omit h in
/-- Let `α : A ⟶ D` and `β : D ⟶ D'` be morphisms of bounded coherent complexes supported over `T`,
with `Rf_*β = 0`, and `m` an endomorphism of `A` which is invertible outside `T'`, such that `m ≫ α`
factors through a complex with direct image zero.  If `Φ^{T'}_f` is full, then `α ≫ β` factors
through a complex with direct image zero. -/
theorem exists_supportedKernel_fac_comp {W : AlgebraicSpaces B S hS} {i : W ⟶ X}
    (hi : IsEtale B S hS i.hom) (hiT : T ∩ (Set.range (ptsMap i))ᶜ = T')
    {A D D' E : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : A ⟶ D) (β : D ⟶ D')
    (hβ : (push f).map β.hom = 0) (m : A ⟶ A) (hm : IsIso ((pull (pullback.fst f i)).map m.hom))
    (hE : supportedKernel f T E) (a : A ⟶ E) (b : E ⟶ D) (hab : a ≫ b = m ≫ α) :
    ∃ (K : _) (_ : supportedKernel f T K) (a' : A ⟶ K) (b' : K ⟶ D'), a' ≫ b' = α ≫ β := by
  let q := toSupportedQuotient f T
  let Φ := quotientPush f hX hf hT
  let L := supportedPull (pullback.fst f i) (isFlatHom_fst (f := f) (isFlat_of_isEtale B S hS hi))
    (preimage_ptsMap_fst_eq f i T).subset
  obtain ⟨G, c, d, hG⟩ := distinguished_cocone_triangle m
  have hm₀ : q.map m ≫ q.map α = 0 := by
    rw [← q.map_comp, ← hab, q.map_comp, (ObjectProperty.isZero_obj_of_isLocalization_trW
      (supportedKernel f T) q hE).eq_of_tgt (q.map a) 0, zero_comp]
  obtain ⟨α', hα'⟩ := Triangle.yoneda_exact₂ _ (q.map_distinguished _ hG) (q.map α) hm₀
  have hL : IsIso (L.map m) := (isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)).1 hm
  have hG₀ : IsZero (L.obj G) :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hG)).2 hL
  have hGs : supp Y G.obj ⊆ ptsMap f ⁻¹' T' := by
    have := (isZero_pull_iff_supp_subset_compl_range (pullback.fst f i)
      (isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback f i).flip hi) _).1
        ((ObjectProperty.ι _).map_isZero hG₀)
    intro y hy
    rw [← hiT]
    refine ⟨G.property.2 hy, fun ⟨w, hw⟩ ↦ this hy ?_⟩
    obtain ⟨z, hz, -⟩ := exists_points_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f i)) y w hw.symm
    exact ⟨z, hz⟩
  have hβ' : Φ.map (q.map β) = 0 := quotientPush_map_map_eq_zero hX hf hT hβ
  have : α' ≫ q.map β = 0 :=
    (bijective_quotientPush_map hsq hX hf hT' hT'U hT hT'T G D' (.inl hGs)).1
      (by rw [Φ.map_comp, hβ', comp_zero, Φ.map_zero])
  refine ((supportedKernel f T).map_eq_zero_iff_exists_fac q _).1 ?_
  rw [q.map_comp, hα', Category.assoc]
  exact (congrArg _ this).trans comp_zero

end Smaller

/-! ### The theorem -/

section Affine

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ Affine.space U} (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
  (h : IsStructureUnitIso f) {T : Set (Pts (Affine.space U))} (hT : IsClosed T)

/-- Over the open subscheme where `t` is invertible the powers of `t` act by isomorphisms. -/
private lemma isIso_pull_map_mulNatTrans_app_pow {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] {g : U' ⟶ U} {t : Γ((toScheme B S hS).obj U, ⊤)}
    (hg : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away t Γ((toScheme B S hS).obj U', ⊤)) (n : ℕ)
    (A : AlgebraicSpace.D B S hS Y) :
    IsIso ((pull (pullback.fst f (representedSpaceMap B S hS g))).map
      ((mulNatTrans f (t ^ n)).app A)) := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  have hu : IsUnit ((representedAffineCommRingCatHom B S hS g).hom (t ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit t).pow n
  rw [pull_map_mulNatTrans_app_of_comp_eq g f (pullback.snd f _) (pullback.fst f _)
    pullback.condition]
  exact isIso_mulNatTrans_app_of_isUnit _ hu _

include h hT in
/-- The induction step of the proof of Theorem 4.13: if `Φ^{T'}_f` is fully faithful for all closed
subsets `T' ⊊ T`, then the composite of two morphisms of bounded coherent complexes supported over
`T` that `Rf_*` kills factors through a complex with direct image zero. -/
theorem exists_supportedKernel_fac_comp_of_forall_ssubset
    (H : ∀ p : (toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm p ∈ T →
      (quotientPushLocal f hX hf p).Full ∧ (quotientPushLocal f hX hf p).Faithful)
    (ih : ∀ (T' : Set (Pts (Affine.space U))) (hT' : IsClosed T'), T' ⊂ T →
      (quotientPush f hX hf hT').Full ∧ (quotientPush f hX hf hT').Faithful) (hne : T.Nonempty)
    {A D D' : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : A ⟶ D) (β : D ⟶ D')
    (hα : (push f).map α.hom = 0) (hβ : (push f).map β.hom = 0) :
    ∃ (K : _) (_ : supportedKernel f T K) (a : A ⟶ K) (b : K ⟶ D'), a ≫ b = α ≫ β := by
  let := linear f
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  obtain ⟨p, hpT, hp⟩ := exists_preimage_stalkHom_eq_singleton hT hne
  obtain ⟨t, C, a, b, ht, hC, hab, hC₀⟩ :=
    exists_comp_eq_smul_of_quotientPushLocal hX hf h hp (H p hpT) α hα
  obtain ⟨U', _, g, hg, hi⟩ := exists_isLocalizationAway_isOpenImmersion t
  let i := representedSpaceMap B S hS g
  have hi' := isEtale_of_isOpenImmersion B S hS hi
  have hr : Set.range (ptsMap i) = (Affine.zeroLocusPoints U (Ideal.span {t}))ᶜ :=
    Affine.range_ptsMap_schemeSpaceMap_of_isLocalizationAway g t hg
  obtain ⟨C₂, a', b', hab', hC₂⟩ := exists_supported_pull_comp_eq hX hf hT hg hi α hC a b hab hC₀
  let T' := T ∩ (Set.range (ptsMap i))ᶜ
  have hT' : IsClosed T' := hT.inter
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hi).isOpen_range.isClosed_compl
  have hT'T : T' ⊂ T := ⟨Set.inter_subset_left, fun hs ↦ (hs hpT).2 (hr ▸ ht)⟩
  obtain ⟨_, _⟩ := ih T' hT' hT'T
  obtain ⟨V, hsq, hV⟩ := exists_isElementaryDistinguishedSquare_id (Affine.space U) hT'
  obtain ⟨E, hE, c, r, hcr⟩ :=
    exists_supportedKernel_and_retraction hsq hX hf h hT' hV.ge hT hT'T.1 hi' rfl hC₂
  let j := pullback.fst f i
  obtain ⟨s, ⟨n, rfl⟩, δ₁, δ₂, hδ⟩ := exists_comp_eq_smul hY (Submonoid.powers t) hg
    (IsPullback.of_hasPullback f i) A.property.1 D.property.1 E.property.1 α.hom
    (a' ≫ (pull j).map c.hom) (r ≫ b') (by rw [Category.assoc, reassoc_of% hcr, hab'])
  have hm := isIso_pull_map_mulNatTrans_app_pow (f := f) hg n A.obj
  exact exists_supportedKernel_fac_comp hsq hX hf hT' hV.ge hT hT'T.1 hi' rfl α β hβ
    (ObjectProperty.homMk ((mulNatTrans f (t ^ n)).app A.obj)) hm hE (ObjectProperty.homMk δ₁)
    (ObjectProperty.homMk δ₂) (ObjectProperty.hom_ext _ hδ)

include h in
/-- **Theorem 4.13** (`thm:affine-pointwise`): let `R` be a Noetherian ring, `X = Spec R`,
`f : Y ⟶ X` a proper morphism from an algebraic space with `𝒪_X ≅ Rf_*𝒪_Y`, and `T` a closed subset
of `X`.  If the functor `Φ^{𝔭}` of the projection `Y ×_X Spec R_𝔭 ⟶ Spec R_𝔭` is fully faithful for
every `𝔭 ∈ T`, then `Φ^T_f` is fully faithful.

Source statement: "Let $R$ be a Noetherian ring. Set $X := \operatorname{Spec}(R)$. Suppose
$f\colon Y \to X$ is a proper morphism from an algebraic space $Y$ satisfying
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Pick a closed subset $T \subseteq X$. For a
prime ideal $\mathfrak{p}$ of $R$, denote also by $\mathfrak{p}$ the closed point of
$\operatorname{Spec}(R_{\mathfrak{p}})$. Set $p^\prime\colon Y \times_X
\operatorname{Spec}(R_{\mathfrak{p}}) \to \operatorname{Spec}(R_{\mathfrak{p}})$ to be the
projection. Assume that $\Phi^{\{\mathfrak{p}\}}_{p^\prime}$ is fully faithful for every
$\mathfrak{p} \in T$. Then $\Phi^T_f$ is fully faithful."

The scheme `X` is an affine Noetherian scheme `U` of the site; `R_𝔭` is its local ring at `p`. -/
@[paper Lan26m "thm:affine-pointwise"]
theorem full_and_faithful_quotientPush_of_forall_quotientPushLocal
    (H : ∀ p : (toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm p ∈ T →
      (quotientPushLocal f hX hf p).Full ∧ (quotientPushLocal f hX hf p).Faithful) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful := by
  have := noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS
    (Affine.space U).1 (Affine.space U).2 hX.1 hX.2.2
  let Z : TopologicalSpace.Closeds (Pts (Affine.space U)) := ⟨T, hT⟩
  change (quotientPush f hX hf Z.isClosed).Full ∧ (quotientPush f hX hf Z.isClosed).Faithful
  replace H : ∀ p : (toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm p ∈ Z →
      (quotientPushLocal f hX hf p).Full ∧ (quotientPushLocal f hX hf p).Faithful := H
  clear_value Z
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
  refine (full_and_faithful_quotientPush_iff hX hf h Z.isClosed).2 fun A D α hα ↦ ?_
  obtain ⟨K, a, b, rfl, ha, hb⟩ :=
    exists_comp_eq_of_push_map_eq_zero_of_dbCohSupported hX hf h Z.isClosed α hα
  rcases (Z : Set (Pts (Affine.space U))).eq_empty_or_nonempty with hZ | hne
  · have hA : IsZero A.obj := Openness.isZero_of_supp_eq_empty <|
      Set.subset_empty_iff.1 (A.property.2.trans (by simp [hZ]))
    exact ⟨A, isZero_push_obj f hA, 𝟙 A, a ≫ b, Category.id_comp _⟩
  · exact exists_supportedKernel_fac_comp_of_forall_ssubset hX hf h Z.isClosed H
      (fun T' hT' hT'Z ↦ ih ⟨T', hT'⟩ hT'Z fun p hp ↦ H p (hT'Z.1 hp)) hne a b ha hb

end Affine

end DCAG.DirectImageLocalization
