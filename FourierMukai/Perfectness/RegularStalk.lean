/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Noetherian
public import FourierMukai.AlgebraicSpace.ResidueField.Defs
public import FourierMukai.BaseChange.BoundedCoherent.Coherent
public import FourierMukai.BaseChange.BoundedCoherent.SingleModule
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.ClosedImmersionLift
public import FourierMukai.ForStacks.RingTheory.RegularLocalRing.PerfectResidueField
public import FourierMukai.Perfectness.AffineResidueField
public import FourierMukai.Perfectness.ClosedImmersionStalk
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionProper
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOpenLocusOfApproximation

/-!
# Regularity of local rings from a perfect direct image

Let `i : Z ⟶ T` be a closed immersion from a regular affine space into a Noetherian affine scheme
such that `Ri_*𝒪_Z` is perfect.  Then `T` is regular at every point of the image of `i`.

## Main results

* `FourierMukai.Perfectness.isRegularLocalRing_stalk_of_perf_push`: the regularity.

## References

* [GL26b], proof of Lemma 5.6
* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
* [Stacks Project, Tag 00OC](https://stacks.math.columbia.edu/tag/00OC)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `t : Z ⟶ Spec 𝒪_{T,p}` be a closed immersion from an affine space whose image contains the
closed point.  Then the closed immersion `g_p : Spec κ(p) ⟶ Spec 𝒪_{T,p}` is the composition of a
closed immersion `Spec κ(p) ⟶ Z` with `t` ([Stacks, Tag 0356]). -/
theorem exists_isClosedImmersion_comp_eq (T : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T) {Z : AlgebraicSpaces B S hS}
    (t : Z ⟶ Space.yonedaSpace B S hS (stalkObject T p)) (ht : IsClosedImmersion B S hS t.hom)
    (hZ : IsAffineSpace B S hS Z.1) (z : Pts Z)
    (hz : pointsToScheme B S hS _ (pointsMap B S hS Z.1 t.hom z) =
      IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p)) :
    ∃ m : Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject T p) ⟶ Z,
      IsClosedImmersion B S hS m.hom ∧
        m ≫ t = representedSpaceMap B S hS (residueFieldObjectHom T p) := by
  obtain ⟨W, -, ⟨e⟩⟩ := hZ
  let φ : W ⟶ stalkObject T p := yoneda.preimage (e.inv ≫ t.hom)
  have hφ : yoneda.map φ = e.inv ≫ t.hom := yoneda.map_preimage _
  have hc : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map φ) := by
    refine (presheaf_yoneda_map_iff B S hS
      (P := @AlgebraicGeometry.IsClosedImmersion.{u}) inferInstance φ).1 ?_
    rw [hφ]
    exact MorphismProperty.RespectsIso.precomp _ e.inv t.hom ht
  let c : (BigFppfOver.toScheme B S hS).obj W ⟶
    Spec (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p) :=
      (BigFppfOver.toScheme B S hS).map φ
  have : AlgebraicGeometry.IsClosedImmersion c := hc
  have he : pointsMap B S hS _ (yoneda.map φ) (pointsMap B S hS Z.1 e.hom z) =
      pointsMap B S hS Z.1 t.hom z := by
    refine (congrFun (pointsMap_comp B S hS _ e.hom (yoneda.map φ)) z).symm.trans ?_
    rw [hφ, e.hom_inv_id_assoc]
  obtain ⟨l, hl, hlc⟩ := AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_SpecMap_residue p c
    ⟨pointsToScheme B S hS W (pointsMap B S hS Z.1 e.hom z),
      (pointsToScheme_pointsMap B S hS φ _).symm.trans ((congrArg _ he).trans hz)⟩
  let ℓ : AlgebraicSpace.residueFieldObject T p ⟶ W := Over.homMk ⟨l⟩ (by
    rw [← Over.w φ, ← Over.w (residueFieldObjectHom T p)]
    exact InducedCategory.hom_ext ((Category.assoc _ _ _).symm.trans congr($hl ≫ _)))
  have hℓ : ℓ ≫ φ = residueFieldObjectHom T p := Over.OverMorphism.ext (InducedCategory.hom_ext hl)
  refine ⟨ObjectProperty.homMk (yoneda.map ℓ ≫ e.inv), ?_, ?_⟩
  · exact MorphismProperty.RespectsIso.postcomp _ e.inv _ ((presheaf_yoneda_map_iff B S hS
      (P := @AlgebraicGeometry.IsClosedImmersion.{u}) inferInstance ℓ).2 hlc)
  · refine ObjectProperty.hom_ext _ ?_
    change (yoneda.map ℓ ≫ e.inv) ≫ t.hom = yoneda.map (residueFieldObjectHom T p)
    rw [Category.assoc, ← hφ, ← Functor.map_comp, hℓ]

/-- Let `T` be a Noetherian scheme and `p` a point of `T`.  If the direct image of
`𝒪_{Spec κ(p)}` on `Spec 𝒪_{T,p}` is perfect, then `𝒪_{T,p}` is regular
([Stacks, Tag 00OC]). -/
theorem isRegularLocalRing_stalk_of_perf_push_residueField (T : BigFppfOver B S hS)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (p : (BigFppfOver.toScheme B S hS).obj T)
    (h : Perf _ ((push (representedSpaceMap B S hS (residueFieldObjectHom T p))).obj
      (IntegralTransform.structureObj _))) :
    IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p) := by
  let Y := (BigFppfOver.toScheme B S hS).obj T
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.residueFieldObject T p)) :=
    inferInstanceAs (IsAffine (Spec (Y.residueField p)))
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (stalkObject T p)) :=
    inferInstanceAs (IsAffine (Spec (Y.presheaf.stalk p)))
  have h' := isPerfect_single_restrictScalars_of_perf_push (residueFieldObjectHom T p) h
  let e : Γ((BigFppfOver.toScheme B S hS).obj (stalkObject T p), ⊤) ≃+* Y.presheaf.stalk p :=
    (Scheme.ΓSpecIso (Y.presheaf.stalk p)).commRingCatIsoToRingEquiv
  let e' : Γ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.residueFieldObject T p), ⊤) ≃+*
    Y.residueField p :=
    (Scheme.ΓSpecIso (Y.residueField p)).commRingCatIsoToRingEquiv
  have : IsLocalRing Γ((BigFppfOver.toScheme B S hS).obj (stalkObject T p), ⊤) :=
    e.symm.isLocalRing
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj (stalkObject T p), ⊤) :=
    isNoetherianRing_of_ringEquiv _ e.symm
  have hs : Function.Surjective (representedAffineRingHom B S hS (residueFieldObjectHom T p)) := by
    have hn : ∀ a, e' (representedAffineRingHom B S hS (residueFieldObjectHom T p) a) =
        Y.residue p (e a) := fun a ↦
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (Y.residue p)) a
    intro b
    obtain ⟨a, ha⟩ := Y.residue_surjective p (e' b)
    exact ⟨e.symm a, e'.injective (by rw [hn, e.apply_symm_apply, ha])⟩
  have := IsRegularLocalRing.of_surjective_of_isPerfect
    (e'.toMulEquiv.isField (Field.toIsField _)) _ hs h'
  exact IsRegularLocalRing.of_ringEquiv e

/-- Let `i : Z ⟶ T` be a morphism and `z` a point of `Z` with image `p` in the scheme `T`.  Then
`Z ×_T Spec 𝒪_{T,p}` has a point over the closed point of `Spec 𝒪_{T,p}`. -/
private theorem exists_pointsMap_pullback_snd_eq_closedPoint (T : BigFppfOver B S hS)
    {Z : AlgebraicSpaces B S hS} (i : Z ⟶ Space.yonedaSpace B S hS T) (z : Pts Z)
    {p : (BigFppfOver.toScheme B S hS).obj T}
    (hp : pointsToScheme B S hS T (pointsMap B S hS Z.1 i.hom z) = p) :
    ∃ w : Pts (pullback i (stalkHom T p)),
      pointsToScheme B S hS _ (pointsMap B S hS _ (pullback.snd i (stalkHom T p)).hom w) =
        IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p) := by
  obtain ⟨q, hq⟩ := surjective_pointsToScheme B S hS (stalkObject T p)
    (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p))
  have hqp : pointsMap B S hS Z.1 i.hom z = pointsMap B S hS _ (stalkHom T p).hom q := by
    refine injective_pointsToScheme B S hS T (hp.trans ?_)
    refine Eq.trans ?_ (pointsToScheme_pointsMap B S hS (stalkObjectHom T p) q).symm
    rw [hq]
    exact (Scheme.fromSpecStalk_closedPoint (X := (BigFppfOver.toScheme B S hS).obj T)
      (x := p)).symm
  obtain ⟨w, -, hw⟩ := exists_point_of_isPullback B S hS (.of_hasPullback i (stalkHom T p)) z q hqp
  exact ⟨w, by rw [hw, hq]⟩

/-- Let `i : Z ⟶ T` be a closed immersion into a Noetherian scheme and `p` a point of `T`.  Then
`Z ×_T Spec 𝒪_{T,p}` is a closed subspace of `Spec 𝒪_{T,p}`, and it is affine and Noetherian. -/
private theorem isClosedImmersion_and_isAffineSpace_and_isNoetherianSpace_pullback_stalkHom
    (T : BigFppfOver B S hS)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    {Z : AlgebraicSpaces B S hS} {i : Z ⟶ Space.yonedaSpace B S hS T}
    (hi : IsClosedImmersion B S hS i.hom) (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsClosedImmersion B S hS (pullback.snd i (stalkHom T p)).hom ∧
      IsAffineSpace B S hS (pullback i (stalkHom T p)).1 ∧
        IsNoetherianSpace (pullback i (stalkHom T p)) := by
  have ht : IsClosedImmersion B S hS (pullback.snd i (stalkHom T p)).hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom _ _ _ (.of_hasPullback _ _)) hi
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (stalkObject T p)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian
      (Spec (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p)))
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (stalkObject T p)) :=
    inferInstanceAs (IsAffine (Spec (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p)))
  exact ⟨ht, isAffineSpace_of_isAffineHom _ (isAffineHom_of_isClosedImmersion B S hS _ ht)
      (isAffineSpace_yoneda B S hS (stalkObject T p) this),
    BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd i (stalkHom T p))
      (AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian _)
      (isProper_of_isClosedImmersion B S hS (pullback i (stalkHom T p)).2
        (Space.yonedaSpace B S hS (stalkObject T p)).2 _ ht)⟩

/-- Let `i : Z ⟶ T` be a closed immersion from a regular affine space into an affine Noetherian
scheme with `Ri_*𝒪_Z` perfect.  Then the local ring of `T` at the image of every point of `Z` is
regular. -/
theorem isRegularLocalRing_stalk_of_perf_push
    (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    {Z : AlgebraicSpaces B S hS} {i : Z ⟶ Space.yonedaSpace B S hS T}
    (hi : IsClosedImmersion B S hS i.hom) (hZaff : IsAffineSpace B S hS Z.1)
    (hreg : IsRegularSpace Z) (h : Perf _ ((push i).obj (IntegralTransform.structureObj Z)))
    (z : Pts Z) :
    IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk
      (pointsToScheme B S hS T (pointsMap B S hS Z.1 i.hom z))) := by
  let p := pointsToScheme B S hS T (pointsMap B S hS Z.1 i.hom z)
  have hT := AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian T
  have hfp : IsFinitePresentation B S hS i.hom :=
    isFinitePresentation_of_isFiniteType B S hS Z.2 (Space.yonedaSpace B S hS T).2 i.hom hT.2.2
      (isFiniteType_of_isClosedImmersion B S hS i.hom hi)
      (isQuasiSeparated_of_isAffineHom_hom i (isAffineHom_of_isClosedImmersion B S hS i.hom hi))
  have sq : IsPullback (pullback.fst i (stalkHom T p)) (pullback.snd i (stalkHom T p)) i
      (stalkHom T p) := .of_hasPullback _ _
  let t := pullback.snd i (stalkHom T p)
  obtain ⟨ht, hP, hNP⟩ :=
    isClosedImmersion_and_isAffineSpace_and_isNoetherianSpace_pullback_stalkHom T hi p
  obtain ⟨w, hw⟩ := exists_pointsMap_pullback_snd_eq_closedPoint T i z (p := p) rfl
  obtain ⟨m, hm, hmt⟩ := exists_isClosedImmersion_comp_eq T p t ht hP w hw
  have hO := BaseChange.dbCoh_push_structureObj_of_isClosedImmersion hNP m hm
  have hperf := perf_push_of_dbCoh_of_isPullback_stalkHom T p sq hfp hZaff hreg h hO
  have hcomp := RingedSite.IsPerfect.of_iso _ hperf
    ((smallEtaleDerivedPushforwardCompIso B S hS m t).app (IntegralTransform.structureObj _))
  rw [hmt] at hcomp
  exact isRegularLocalRing_stalk_of_perf_push_residueField T p hcomp

end FourierMukai.Perfectness
