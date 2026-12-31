/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionFactorization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedRestrictScalars
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ClosedImmersionPushforward
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.GlobalSections
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Subspaces
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AffineBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Ascent
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AscentCriterion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Annihilation
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.ArtinRees
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Cofinal
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Factorization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Product
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.DenseImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibreIndex

/-!
# Localization from an acyclic chain of ideals

Let `(R, 𝔪)` be a Noetherian local ring with closed point `x`, and let `f : Y ⟶ Spec R` be a proper
morphism of algebraic spaces with `𝒪 ≅ Rf_*𝒪_Y`.  If `𝒪_Y` has an acyclic chain of ideals, then
`Φ^{x}_f` is an equivalence.

## Main results

* `DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_isAcyclicChain`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 7.4.

## Tags

derived direct image, Verdier quotient, acyclic chain of ideals, localization
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open DCAG.AlgebraicSpace DCAG.IntegralTransform

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

variable [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] {f : Y ⟶ Affine.space U}
  {I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule}

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] [IsAffine ((toScheme B S hS).obj U)] in
/-- The map of global functions of the composite `Spec (A' / J) ⟶ Spec A' ⟶ Spec A`, for
`A ⟶ A'` surjective: it is surjective, and its kernel is the preimage of `J`. -/
private theorem surjective_and_ker_specQuotientSiteHom_comp {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] {c : U' ⟶ U}
    (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom)
    (J : Ideal Γ((toScheme B S hS).obj U', ⊤)) :
    Function.Surjective ((toScheme B S hS).map (specQuotientSiteHom B S hS U' J ≫ c)).appTop.hom ∧
      RingHom.ker ((toScheme B S hS).map (specQuotientSiteHom B S hS U' J ≫ c)).appTop.hom =
        J.comap ((toScheme B S hS).map c).appTop.hom := by
  have : IsAffine ((toScheme B S hS).obj (specQuotientOverSite B S hS U' J)) :=
    inferInstanceAs (IsAffine (Spec _))
  have hq := (IsClosedImmersion.isAffine_surjective_of_isAffine
    ((toScheme B S hS).map (specQuotientSiteHom B S hS U' J))).2
  rw [Functor.map_comp, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  exact ⟨hq.comp hs, (RingHom.comap_ker _ _).symm.trans
    (congrArg (Ideal.comap _) (ker_appTop_specQuotientSiteHom B S hS U' J))⟩

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] in
/-- `Spec (A / J)` is Noetherian when `Spec A` is. -/
private theorem isNoetherianSpace_specQuotient (hU : IsNoetherianSpace (Affine.space U))
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)) :=
  BaseChange.isNoetherianSpace_of_isProperHom (specQuotientHom J) hU
    (isProper_of_isClosedImmersion B S hS (Affine.space _).2 (Affine.space U).2 _
      (isClosedImmersion_specQuotientHom J))

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- The induction step in the setting of `isEquivalence_quotientPushTop_of_isAcyclicChain`: the
ideal of `Zⱼ₋₁` in `𝒪_{Zⱼ}` is annihilated by the maximal ideal of the base. -/
private theorem idealSmul_kernelIdealSheaf_eq_bot (hI : IsAcyclicChain f I) {n : ℕ}
    {Z Z' : AlgebraicSpaces B S hS} {h : Z ⟶ Y} (hc : IsClosedImmersion B S hS h.hom)
    (hh : kernelIdealSheaf B S hS h = I (n + 1)) {j : Z' ⟶ Z}
    (hj : kernelIdealSheaf B S hS (j ≫ h) = I n) {U' : BigFppfOver B S hS} {c : U' ⟶ U}
    [IsLocalRing Γ((toScheme B S hS).obj U', ⊤)]
    (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom)
    {p : Z ⟶ Affine.space U'} (hpc : p ≫ schemeSpaceMap c = h ≫ f) :
    DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
      (kernelIdealSheaf B S hS j)
      (baseIdealSheaf p (maximalIdeal Γ((toScheme B S hS).obj U', ⊤))) = ⊥ := by
  have hm := IsLocalRing.map_maximalIdeal_of_surjective _ hs
  have h₁ := idealSmul_kernelIdealSheaf_baseIdealSheaf_eq_bot f h hc j
    (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) (by
      rw [hj, hh]
      exact hI.smul_le n)
  exact (congrArg (DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Z))
    (kernelIdealSheaf B S hS j)) ((congrArg (baseIdealSheaf p) hm).symm.trans
      ((baseIdealSheaf_comp_schemeSpaceMap p c _).symm.trans
        (congrArg (baseIdealSheaf · _) hpc)))).trans h₁

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] [IsAffine ((toScheme B S hS).obj U)] in
/-- The square of a morphism `p` over `c` and that of `p'` over `q` compose. -/
private lemma comp_schemeSpaceMap_comp_eq {Z Z' : AlgebraicSpaces B S hS}
    {V V' : BigFppfOver B S hS} {c : V ⟶ U} {q : V' ⟶ V}
    {p : Z ⟶ Affine.space V} {p' : Z' ⟶ Affine.space V'} {j : Z' ⟶ Z}
    {h : Z ⟶ Y} (hp' : p' ≫ schemeSpaceMap q = j ≫ p) (hp : p ≫ schemeSpaceMap c = h ≫ f) :
    p' ≫ schemeSpaceMap (q ≫ c) = (j ≫ h) ≫ f :=
  (congrArg (p' ≫ ·) ((schemeSpaceFunctor B S hS).map_comp _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ schemeSpaceMap c) hp').trans
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hp).trans (Category.assoc _ _ _).symm))))

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] [IsAffine ((toScheme B S hS).obj U)] in
/-- The functions which vanish after pullback to `V` and `Z` are those which vanish on `Z`. -/
private lemma comap_ker_globalFunctionsOfMap {Z : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    {c : V ⟶ U} {p : Z ⟶ Affine.space V} {g : Z ⟶ Affine.space U} (w : p ≫ schemeSpaceMap c = g) :
    (RingHom.ker (globalFunctionsOfMap p)).comap ((toScheme B S hS).map c).appTop.hom =
      RingHom.ker (globalFunctionsOfMap g) := by
  ext a
  have he := globalFunctionsOfMap_apply_eq (p := p) (c := c) (g := g) w a
  exact ⟨fun ha ↦ he.trans ha, fun ha ↦ he.symm.trans ha⟩

/-- A quotient of a local ring by a proper ideal is local. -/
private lemma isLocalRing_of_surjective_of_ker_le {A A' : Type*} [CommRing A] [CommRing A']
    [IsLocalRing A] {φ : A →+* A'} (hφ : Function.Surjective φ)
    (h : RingHom.ker φ ≤ maximalIdeal A) : IsLocalRing A' :=
  have : Nontrivial A' := (subsingleton_or_nontrivial _).resolve_left fun _ ↦
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (le_trans (fun _ _ ↦ Subsingleton.elim _ _) h))
  .of_surjective' _ hφ

/-- Let `h : Z ⟶ Y` be the closed immersion with ideal `Iₙ₊₁`, and let `f ∘ h` factor as a proper
morphism `p : Z ⟶ Spec R'` followed by the closed immersion `Spec R' ⟶ Spec R` whose ideal is the
kernel of `R ⟶ Γ(Z, 𝒪_Z)`.  Then `Φ_p` is an equivalence. -/
private theorem isEquivalence_quotientPushTop_of_isAcyclicChain (hf : IsProperHom f)
    (hu : IsStructureUnitIso f) (hI : IsAcyclicChain f I) (n : ℕ) {Z : AlgebraicSpaces B S hS}
    {h : Z ⟶ Y} (hc : IsClosedImmersion B S hS h.hom) (hh : kernelIdealSheaf B S hS h = I (n + 1))
    {U' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U')] {c : U' ⟶ U}
    (hs : Function.Surjective ((toScheme B S hS).map c).appTop.hom)
    (hk : RingHom.ker ((toScheme B S hS).map c).appTop.hom =
      RingHom.ker (globalFunctionsOfMap (h ≫ f)))
    {p : Z ⟶ Affine.space U'} (hU' : IsNoetherianSpace (Affine.space U')) (hp : IsProperHom p)
    (hpc : p ≫ schemeSpaceMap c = h ≫ f) : (quotientPushTop p hU' hp).IsEquivalence := by
  induction n generalizing Z U' with
  | zero =>
    have : (RingHom.ker ((toScheme B S hS).map c).appTop.hom).IsMaximal :=
      (hk.trans (hI.ker_eq_maximalIdeal hh)) ▸ maximalIdeal.isMaximal _
    exact isEquivalence_quotientPushTop_of_isField hU' p hp
      (hI.isStructureUnitIso hf hu le_rfl hc hh hs hk hp hpc)
      ((RingHom.quotientKerEquivOfSurjective hs).symm.toMulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 this))
  | succ n ih =>
    have hle := hI.ker_le_maximalIdeal (Nat.le_add_left 1 _) hh
    have := isLocalRing_of_surjective_of_ker_le hs (hk.le.trans hle)
    obtain ⟨Z', h', hc', hh'⟩ := hI.exists_kernelIdealSheaf_eq (n + 1)
    obtain ⟨j, rfl⟩ := exists_comp_eq_of_kernelIdealSheaf_le B S hS h hc h'
      (hh.le.trans ((hI.antitone (Nat.le_succ _)).trans hh'.ge))
    have hj := isClosedImmersion_of_comp_of_isSeparated B S hS j.hom h.hom hc'
      (isSeparated_of_isClosedImmersion B S hS _ hc)
    let J := RingHom.ker (globalFunctionsOfMap (j ≫ p))
    obtain ⟨p', hp', -⟩ := (existsUnique_comp_specQuotientHom_eq (j ≫ p) J le_rfl).1
    obtain ⟨hpr, H⟩ := isEquivalence_quotientPushTop_of_isClosedImmersion hU' p hp
      (hI.isStructureUnitIso hf hu (Nat.le_add_left 1 _) hc hh hs hk hp hpc) J j hj
      (idealSmul_kernelIdealSheaf_eq_bot hI hc hh hh' hs hpc) p' hp'
    have hU'' := isNoetherianSpace_specQuotient hU' J
    have hpc' : p' ≫ schemeSpaceMap (specQuotientSiteHom B S hS U' J ≫ c) = (j ≫ h) ≫ f :=
      comp_schemeSpaceMap_comp_eq hp' hpc
    obtain ⟨hs', hk'⟩ := surjective_and_ker_specQuotientSiteHom_comp hs J
    have : IsAffine ((toScheme B S hS).obj (specQuotientOverSite B S hS U' J)) :=
      inferInstanceAs (IsAffine (Spec _))
    exact H hU'' hpr (ih hc' hh' hs' (hk'.trans (comap_ker_globalFunctionsOfMap
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hpc).trans (Category.assoc _ _ _).symm))))
      hU'' hpr hpc')

/-- Let `h : Z ⟶ Y` be the closed immersion with ideal `Iⱼ`, where `j ≥ 1`, and let `J` be the
kernel of `R ⟶ Γ(Z, 𝒪_Z)`.  If `p : Z ⟶ Spec (R / J)` is the morphism induced by `f`, then
`𝒪 ≅ Rp_*𝒪_Z`, and `Φ_p` is an equivalence. -/
private theorem isStructureUnitIso_and_isEquivalence_quotientPushTop
    (hU : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f) (hu : IsStructureUnitIso f)
    (hI : IsAcyclicChain f I) (n : ℕ) {Z : AlgebraicSpaces B S hS} {h : Z ⟶ Y}
    (hc : IsClosedImmersion B S hS h.hom) (hh : kernelIdealSheaf B S hS h = I (n + 1))
    {J : Ideal Γ((toScheme B S hS).obj U, ⊤)} (hJ : J = RingHom.ker (globalFunctionsOfMap (h ≫ f)))
    {p : Z ⟶ Affine.space (specQuotientOverSite B S hS U J)} (hpc : p ≫ specQuotientHom J = h ≫ f) :
    IsStructureUnitIso p ∧ ∃ hp : IsProperHom p,
      (quotientPushTop p (isNoetherianSpace_specQuotient hU J) hp).IsEquivalence := by
  have hp : IsProperHom p := isProperHom_of_comp_specQuotientHom hpc
    (isProper_comp B S hS Z.2 Y.2 (Affine.space U).2 h.hom f.hom
      (isProper_of_isClosedImmersion B S hS Z.2 Y.2 h.hom hc) hf)
  have : IsAffine ((toScheme B S hS).obj (specQuotientOverSite B S hS U J)) :=
    inferInstanceAs (IsAffine (Spec _))
  have hs := (IsClosedImmersion.isAffine_surjective_of_isAffine
    ((toScheme B S hS).map (specQuotientSiteHom B S hS U J))).2
  have hk := (ker_appTop_specQuotientSiteHom B S hS U J).trans hJ
  exact ⟨hI.isStructureUnitIso hf hu (Nat.le_add_left 1 n) hc hh hs hk hp hpc, hp,
    isEquivalence_quotientPushTop_of_isAcyclicChain hf hu hI n hc hh hs hk _ hp hpc⟩

/-- In the setting of `isStructureUnitIso_and_isEquivalence_quotientPushTop`, the morphism `p`
exists. -/
private theorem exists_quotientPushTop_isEquivalence (hU : IsNoetherianSpace (Affine.space U))
    (hf : IsProperHom f) (hu : IsStructureUnitIso f) (hI : IsAcyclicChain f I) (n : ℕ)
    {Z : AlgebraicSpaces B S hS} {h : Z ⟶ Y} (hc : IsClosedImmersion B S hS h.hom)
    (hh : kernelIdealSheaf B S hS h = I (n + 1)) :
    ∃ (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
      (p : Z ⟶ Affine.space (specQuotientOverSite B S hS U J)),
      J = RingHom.ker (globalFunctionsOfMap (h ≫ f)) ∧ p ≫ specQuotientHom J = h ≫ f ∧
        IsStructureUnitIso p ∧ ∃ hp : IsProperHom p,
          (quotientPushTop p (isNoetherianSpace_specQuotient hU J) hp).IsEquivalence :=
  Exists.elim (existsUnique_comp_specQuotientHom_eq (h ≫ f) _ le_rfl).1 fun p hp ↦
    ⟨_, p, rfl, hp.1,
      isStructureUnitIso_and_isEquivalence_quotientPushTop hU hf hu hI n hc hh rfl hp.1⟩

attribute [local instance] pointTopology in
/-- If `𝔪ʲ ⊆ J ⊆ 𝔪`, then the closed point `x` of `Spec R` is the image of every point of
`Spec (R / J)`. -/
private theorem ptsMap_specQuotientHom_eq {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {J : Ideal Γ((toScheme B S hS).obj U, ⊤)} {j : ℕ}
    (hj : maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ j ≤ J)
    (y : Pts (Affine.space (specQuotientOverSite B S hS U J))) :
    ptsMap (specQuotientHom J) y = x := by
  have h : ptsMap (specQuotientHom J) y ∈ Affine.zeroLocusPoints U J :=
    (range_ptsMap_specQuotientHom J).le ⟨y, rfl⟩
  refine (schemePointsHomeomorph B S hS U).injective
    (((toScheme B S hS).obj U).isoSpec.hom.homeomorph.injective (Eq.trans ?_
      (pointsToScheme_eq_closedPoint_of_isClosedPt ((toScheme B S hS).obj U).isoSpec hx).symm))
  refine PrimeSpectrum.ext ((maximalIdeal.isMaximal _).eq_of_le ?_ ?_).symm
  · exact (PrimeSpectrum.isPrime _).ne_top
  · exact (PrimeSpectrum.isPrime _).le_of_pow_le (hj.trans h)

/-- If `𝔪ʲ ⊆ J ⊆ 𝔪`, then `Spec (R / J)` has exactly one point. -/
private theorem exists_univ_eq_singleton {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {J : Ideal Γ((toScheme B S hS).obj U, ⊤)} {j : ℕ}
    (hj : maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ j ≤ J)
    (hJ : J ≤ maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) :
    ∃ x' : Pts (Affine.space (specQuotientOverSite B S hS U J)), Set.univ = {x'} := by
  obtain ⟨x', -⟩ : x ∈ Set.range (ptsMap (specQuotientHom J)) := by
    rw [range_ptsMap_specQuotientHom]
    refine (congrArg (· ∈ PrimeSpectrum.zeroLocus (J : Set Γ((toScheme B S hS).obj U, ⊤)))
      (pointsToScheme_eq_closedPoint_of_isClosedPt ((toScheme B S hS).obj U).isoSpec hx)).mpr hJ
  refine ⟨x', (Set.eq_univ_of_forall fun y ↦ ?_).symm⟩
  exact pointsMap_injective_of_isClosedImmersion B S hS _ (isClosedImmersion_specQuotientHom J)
    ((ptsMap_specQuotientHom_eq hx hj y).trans (ptsMap_specQuotientHom_eq hx hj x').symm)

/-- For a one-point space, `Φ^{x}_p = Φ_p`. -/
private theorem isEquivalence_quotientPush_of_univ_eq {X Z : AlgebraicSpaces B S hS} {p : Z ⟶ X}
    {hX : IsNoetherianSpace X} {hp : IsProperHom p} {T : Set (Pts X)} (hT : Set.univ = T)
    (h : (quotientPushTop p hX hp).IsEquivalence) :
    ∃ hT' : IsClosed T, (quotientPush p hX hp hT').IsEquivalence := by
  subst hT
  exact ⟨_, h⟩

/-- The functor `Φ^{x}_f` is fully faithful, by `full_and_faithful_quotientPush_of_cofinal` for the
closed subspaces of the chain: every infinitesimal neighbourhood of the closed fibre lies in one of
them. -/
private theorem full_and_faithful_quotientPush_of_isAcyclicChain
    (hU : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f) (hu : IsStructureUnitIso f)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) (hI : IsAcyclicChain f I) :
    (quotientPush f hU hf hx).Full ∧ (quotientPush f hU hf hx).Faithful := by
  have : IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤) :=
    isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  obtain ⟨c, hc⟩ := exists_le_pow_of_baseIdealSheaf_le f hU hf
    ((isStructureUnitIso_iff_bijective_globalFunctionsOfMap f hf).1 hu).1
    (maximalIdeal Γ((toScheme B S hS).obj U, ⊤))
  refine full_and_faithful_quotientPush_of_cofinal f hU hf hu hx fun b hb ↦ ?_
  obtain ⟨j, hj⟩ := hI.exists_le (b + c) (hb.trans (Nat.le_add_right b c))
  have hj1 : 1 ≤ j := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ hI.one_ne_top (top_le_iff.1 ?_)
    subst h0
    refine hI.zero.ge.trans (hj.trans ((baseIdealSheaf_mono f
      (Ideal.pow_le_pow_right (hb.trans (Nat.le_add_right b c)))).trans ?_))
    exact hI.baseIdealSheaf_pow_le 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  obtain ⟨Z, h, hi, hh⟩ := hI.exists_kernelIdealSheaf_eq (n + 1)
  obtain ⟨J, p, hk, hpc, -, hp, hΦ⟩ :=
    exists_quotientPushTop_isEquivalence hU hf hu hI n hi hh
  obtain ⟨x', hx'⟩ := exists_univ_eq_singleton hx ((hI.pow_le_ker hh).trans hk.ge)
    (hk.le.trans (hI.ker_le_maximalIdeal hj1 hh))
  obtain ⟨hT, hΦ'⟩ := isEquivalence_quotientPush_of_univ_eq hx' hΦ
  exact ⟨Z, h, J, p, isNoetherianSpace_specQuotient hU J, hp, x', hT, hi, hpc,
    hh.le.trans (hj.trans (baseIdealSheaf_mono f (Ideal.pow_le_pow_right (Nat.le_add_right b c)))),
    hc b J (((baseIdealSheaf_le_kernelIdealSheaf_iff f h rfl J).2 hk.le).trans (hh.le.trans hj)),
    hΦ'.faithful⟩

/-- The fibre of `f` over `x` has index `1`: for the closed subspace `h : Z₁ ⟶ Y` with ideal `I₁`,
the object `Rh_*𝒪` is supported on the fibre over `x`, and `RΓ(Y, Rh_*𝒪) ≅ k`. -/
private theorem hasFibreIndexOne_of_isAcyclicChain
    (hU : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f) (hu : IsStructureUnitIso f)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) (hI : IsAcyclicChain f I) :
    HasFibreIndexOne f x := by
  obtain ⟨Z, h, hi, hh⟩ := hI.exists_kernelIdealSheaf_eq 1
  obtain ⟨J, p, hk, hpc, hpu, hp, -⟩ :=
    exists_quotientPushTop_isEquivalence hU hf hu hI 0 hi hh
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hU hf
  have : IsAffine ((toScheme B S hS).obj (specQuotientOverSite B S hS U J)) :=
    inferInstanceAs (IsAffine (Spec _))
  have hs := (IsClosedImmersion.isAffine_surjective_of_isAffine
    ((toScheme B S hS).map (specQuotientSiteHom B S hS U J))).2
  obtain ⟨e⟩ := nonempty_derivedGlobalSections_push_structureObj_iso f h
    (specQuotientSiteHom B S hS U J) hs p hpu hpc
  have hm := (ker_appTop_specQuotientSiteHom B S hS U J).trans
    (hk.trans (hI.ker_eq_maximalIdeal hh))
  refine hasFibreIndexOne_of_iso_residueField f hU hf hx ⟨(push h).obj (structureObj Z), ?_,
    ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (Submodule.quotEquivOfEq _ _ hm).toModuleIso⟩⟩
  have hZ : Fact _ := ⟨(BaseChange.isNoetherianSpace_of_isProperHom p
    (isNoetherianSpace_specQuotient hU J) hp).2.2⟩
  have hs := dbCohSupported_push_single_of_isClosedImmersion h hY hi isClosed_univ
    ((Duality.coh_iff_isCoherent Z _).2 (isCoherent_structureSheaf B S hS Z.1 Z.2))
    (Set.subset_univ _)
  refine ⟨hs.1, hs.2.trans ?_⟩
  rintro _ ⟨z, -, rfl⟩
  refine ((BaseChange.ptsMap_comp_apply h f z).symm.trans ((congrArg (ptsMap · z) hpc.symm).trans
    (BaseChange.ptsMap_comp_apply p _ z))).trans
      (ptsMap_specQuotientHom_eq hx ((hI.pow_le_ker hh).trans hk.ge) _)

/-- **Theorem 7.4** (`thm:tower`).  Let `(R, 𝔪, k)` be a Noetherian local ring with closed point
`x`, and let `f : Y ⟶ Spec R` be a proper morphism of algebraic spaces with `𝒪 ≅ Rf_*𝒪_Y`.  If
`𝒪_Y` has an acyclic chain of ideals, then `Φ^{x}_f` is an equivalence.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $x$.
Suppose $f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Assume that there
exists a chain of ideals of $\mathcal{O}_Y$ satisfying [Definition 7.3 (a), (b), and (c)]. Then
$\Phi^{\{x\}}_f$ is an equivalence."

The ring `R` is the ring of global functions of an affine object `U` of the site. -/
@[paper Lan26m "thm:tower"]
theorem isEquivalence_quotientPush_of_isAcyclicChain (f : Y ⟶ Affine.space U)
    (hU : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f) (h : IsStructureUnitIso f)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule}
    (hI : IsAcyclicChain f I) : (quotientPush f hU hf hx).IsEquivalence := by
  have := (full_and_faithful_quotientPush_of_isAcyclicChain hU hf h hx hI).1
  refine isEquivalence_quotientPush_of_forall_hasFibreIndexOne hU hf hx fun y hy ↦ ?_
  obtain rfl : y = x := hy
  exact hasFibreIndexOne_of_isAcyclicChain hU hf h hx hI

end DCAG.DirectImageLocalization
