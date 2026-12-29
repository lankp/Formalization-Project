/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocusFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.EssSurj
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TopicsForDerivedCategoriesInGeometry.Perfectness.RegularCriterion
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FlatFiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.ProperFiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DiagonalIdeal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.LocusOpen
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Transport
public import TriangulatedCategories.VerdierLocalization.VerdierQuotientZero

/-!
# The singular Fourier–Mukai loci of the ideal sheaf of the diagonal

Let `f : Y ⟶ S'` be a proper flat morphism to a Noetherian algebraic space such that
`𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism, and let `𝓘` be the ideal sheaf of its diagonal.  Then the
loci `fm_sg(𝓘)` and `FM_sg(𝓘)` are the regular locus of `S'`.

## Main results

* `DCAG.AlgebraicSpace.EtaleGerm.isRegularSpace_localSpace_iff`: for an étale germ `(U, u)`
  of `(X, p)`, `Spec 𝒪_{U,u}` is regular if and only if `X` is regular at `p`.
* `DCAG.SingularityCategory.isRegularSpace_of_faithful_transformSg_idealSheaf`: if `Φ_𝓘^sg`
  is faithful, then `S'` is regular.
* `DCAG.SingularityCategory.nonempty_germTransformSg_idealSheaf_iso_shiftFunctor`: at an
  étale germ with regular local ring, `Φ_{𝓘_t}^sg ≅ [-1]`.
* `DCAG.SingularityCategory.fullyFaithfulLocus_idealSheaf`,
  `DCAG.SingularityCategory.equivalenceLocus_idealSheaf`: the loci of Proposition 7.5.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Propositions 1.10 and 7.5.
* [GL26b, Lemma 5.6].
* [Stacks Project, Tag 0AH9](https://stacks.math.columbia.edu/tag/0AH9)

## Tags

singularity category, diagonal, ideal sheaf, regular locus, étale germ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.AlgebraicSpace.EtaleGerm

variable {X : AlgebraicSpaces B S hS} {p : Pts X} (s : EtaleGerm X p)

/-- Let `(U, u)` be an étale germ of `(X, p)`.  Then `X` is regular at the image of a point of
`Spec 𝒪_{U,u}` if and only if `Spec 𝒪_{U,u}` is regular at this point. -/
theorem ptsMap_localHom_mem_regularLocus_iff (y : Pts s.localSpace) :
    ptsMap s.localHom y ∈ regularLocus X ↔ y ∈ regularLocus s.localSpace := by
  have : Flat ((BigFppfOver.toScheme B S hS).map (stalkObjectHom s.U s.point)) :=
    flat_fromSpecStalk _ s.point
  have : IsPreimmersion ((BigFppfOver.toScheme B S hS).map (stalkObjectHom s.U s.point)) :=
    inferInstanceAs (IsPreimmersion (Scheme.fromSpecStalk _ s.point))
  rw [s.ptsMap_localHom]
  exact (ptsMap_mem_regularLocus_iff _ s.isEtale_hom _).trans
    (ptsMap_representedSpaceMap_mem_regularLocus_iff _ y)

/-- Let `(U, u)` be an étale germ of `(X, p)`, for a Noetherian algebraic space `X`.  Then
`Spec 𝒪_{U,u}` is regular if and only if `X` is regular at `p` ([Stacks, Tag 0AH9]). -/
theorem isRegularSpace_localSpace_iff (hX : IsNoetherianSpace X) :
    IsRegularSpace s.localSpace ↔ p ∈ regularLocus X := by
  have hT := s.isNoetherianSpace_localSpace hX
  refine ⟨fun h ↦ ?_, fun h ↦ (isRegularSpace_iff_forall_isClosedPt hT).2 fun q hq ↦ ?_⟩
  · have hp := s.ptsMap_representedSpaceMap_comp_hom (stalkObjectHom s.U s.point)
      (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point))
      Scheme.fromSpecStalk_closedPoint
    exact hp ▸ (s.ptsMap_localHom_mem_regularLocus_iff _).2
      (mem_regularLocus.2 ((isRegularSpace_iff_forall_isRegularAt hT.2.2).1 h _))
  · exact mem_regularLocus.1 <| (s.ptsMap_localHom_mem_regularLocus_iff q).1
      ((SingularityCategory.ptsMap_localHom_of_isClosedPt s hq).symm ▸ h)

end DCAG.AlgebraicSpace.EtaleGerm

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.BaseChange DCAG.Examples.Elliptic
  DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic
  DCAG.RelativelyPerfect
open DCAG.BaseChange (dbCoh_le_dqc)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- Isomorphic kernels induce isomorphic functors on singularity categories. -/
def transformSgIso {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E E' : D B S hS (pullback f₁ f₂)} (e : E ≅ E') (hE : DbCoh _ E) (h₁ : IsRelPerfOverFst f₁ f₂ E)
    (h₂ : IsRelPerfOverSnd f₁ f₂ E) (hE' : DbCoh _ E') (h₁' : IsRelPerfOverFst f₁ f₂ E')
    (h₂' : IsRelPerfOverSnd f₁ f₂ E') :
    transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂ ≅ transformSg f₁ f₂ hS' hf₁ hf₂ hE' h₁' h₂' :=
  dsgMapIso ⟨transformOverMap f₁ f₂ e.hom, transformOverMap f₁ f₂ e.inv,
    by rw [← transformOverMap_comp, e.hom_inv_id, transformOverMap_id],
    by rw [← transformOverMap_comp, e.inv_hom_id, transformOverMap_id]⟩ _ _ _ _

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- Let `f : Y ⟶ S'` be proper and flat such that `𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism.  Then the
base change of `f` along any morphism `t : T ⟶ S'` has the same property, by flat base change. -/
theorem isIso_structureUnit_snd {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hf : IsProperHom f)
    (hfl : IsFlatHom f) (h : IsIso (structureUnit f)) :
    IsIso (structureUnit (pullback.snd f t)) := by
  have sq := IsPullback.of_hasPullback f t
  have := isIso_smallEtaleDerivedBaseChangeMap_of_isFlat sq hf.2.1.2
    (isQuasiSeparated_of_isProper hf) hfl _ (Dqc_structureObj Y)
  have hu := structureUnit_baseChange sq.w
  exact IsIso.of_isIso_fac_left hu.symm

variable (hS' : IsNoetherianSpace S') (hf : IsProperHom f) (hfl : IsFlatHom f)
  (hI : DbCoh _ (idealSheaf f)) (h₁ : IsRelPerfOverFst f f (idealSheaf f))
  (h₂ : IsRelPerfOverSnd f f (idealSheaf f))

include hfl in
/-- Let `f : Y ⟶ S'` be proper and flat with `S'` Noetherian such that `𝒪_{S'} ⟶ Rf_*𝒪_Y` is an
isomorphism, and `𝓘` the ideal sheaf of its diagonal.  If `Φ_𝓘^sg` is faithful, then `S'` is
regular: for `A ∈ D^b_coh(S')` the object `Lf^*A` is annihilated by `Φ_𝓘`, hence perfect, and
`A ≅ Rf_*Lf^*A` is perfect. -/
theorem isRegularSpace_of_faithful_transformSg_idealSheaf (h : IsIso (structureUnit f))
    [(transformSg f f hS' hf hf hI h₁ h₂).Faithful] : IsRegularSpace S' := by
  refine Perfectness.isRegularSpace_of_dbCoh_le_perf hS' fun A hA ↦ ?_
  have hAq : Dqc S' A := dbCoh_le_dqc _ hA
  let M : (DbCoh Y).FullSubcategory :=
    ⟨(pull f).obj A, dbCoh_pull_of_isFlat f hfl hA⟩
  have hb := dbCoh_le_and_perf_le_inverseImage_transformOver f f hS' hf hf hI h₁ h₂
  have hz : IsZero ((dbCohMap (transformOver f f (idealSheaf f)) hb.1).obj M) :=
    IsZero.of_full_of_faithful_of_isZero (DbCoh Y).ι _
      (isZero_transformOver_idealSheaf_pull f hf hfl h hAq)
  have hz' : IsZero ((transformSg f f hS' hf hf hI h₁ h₂).obj ((toDsg Y).obj M)) := by
    rw [transformSg_eq]
    exact ((toDsg Y).map_isZero hz).of_iso ((toDsgCompDsgMapIso _ hb.1 hb.2).app M)
  have hM : IsZero ((toDsg Y).obj M) := (IsZero.iff_id_eq_zero _).2
    ((transformSg f f hS' hf hf hI h₁ h₂).map_injective (hz'.eq_of_src _ _))
  have hp : Perf Y ((pull f).obj A) :=
    (ObjectProperty.isZero_trW_Q_obj_iff (perfDbCoh Y) M).1 hM
  have := isIso_pullPushAdj_unit_app f hf.2.1.2 (isQuasiSeparated_of_isProper hf) h hAq
  exact (Perf S').prop_of_iso (asIso ((pullPushAdj f).unit.app A)).symm
    ((RelativelyPerfect.isQuasiPerfectHom_of_isProperHom hS' hf
      (RelativelyPerfect.hasGlobalFiniteTorDimension_of_isFlatHom f hfl)).perf_push hp)

/-- For an étale germ of `(S', p)` with morphism `t : Spec 𝒪_{U,u} ⟶ S'`, the functor of the base
change `𝓘_t` on singularity categories is the functor of the ideal sheaf of the diagonal of the base
change `f_t` of `f` ([GL26, Proposition 11.4]). -/
theorem nonempty_germTransformSg_idealSheaf_iso {p : Pts S'} (s : EtaleGerm S' p) :
    ∃ (hI' : DbCoh _ (idealSheaf (pullback.snd f s.localHom)))
      (h₁' : IsRelPerfOverFst _ _ (idealSheaf (pullback.snd f s.localHom)))
      (h₂' : IsRelPerfOverSnd _ _ (idealSheaf (pullback.snd f s.localHom))),
      Nonempty (germTransformSg f f hS' hf hfl hf hfl hI h₁ h₂ s ≅
        transformSg (pullback.snd f s.localHom) (pullback.snd f s.localHom)
          (s.isNoetherianSpace_localSpace hS') (isProperHom_snd hf) (isProperHom_snd hf)
          hI' h₁' h₂') := by
  obtain ⟨e⟩ := nonempty_baseChangeKernel_idealSheaf_iso f s.localHom hf hfl
  have h := isRelativelyPerfect_fst_snd_idealSheaf (pullback.snd f s.localHom)
    (isProperHom_snd hf) (isFlatHom_snd f s.localHom hfl)
  refine ⟨dbCoh_idealSheaf _ (s.isNoetherianSpace_localSpace hS') (isProperHom_snd hf), h.1,
    h.2, ?_⟩
  rw [germTransformSg_eq, fibreTransformSg_eq]
  exact ⟨transformSgIso _ _ (s.isNoetherianSpace_localSpace hS') _ _ e
      (dbCoh_baseChangeKernel f f s.localHom hS' (s.isNoetherianSpace_localSpace hS')
        (s.isQuasiAffineHom_localHom hS'.2.1) hf hf hfl hI h₁)
      (isRelPerfOver_baseChangeKernel_localHom f f hS' hf hfl hf hfl s h₁ h₂).1
      (isRelPerfOver_baseChangeKernel_localHom f f hS' hf hfl hf hfl s h₁ h₂).2 _ _ _⟩

/-- Let `(U, u)` be an étale germ of `(S', p)` with `𝒪_{U,u}` regular, and `t : Spec 𝒪_{U,u} ⟶ S'`
its morphism.  Then `Φ_{𝓘_t}^sg ≅ [-1]` on `D_sg(Y ×_{S'} Spec 𝒪_{U,u})`. -/
theorem nonempty_germTransformSg_idealSheaf_iso_shiftFunctor {p : Pts S'} (s : EtaleGerm S' p)
    (hs : IsRegularSpace s.localSpace) :
    Nonempty (germTransformSg f f hS' hf hfl hf hfl hI h₁ h₂ s ≅
      shiftFunctor (Dsg (pullback f s.localHom)) (-1 : ℤ)) := by
  obtain ⟨hI', h₁', h₂', ⟨e⟩⟩ :=
    nonempty_germTransformSg_idealSheaf_iso f hS' hf hfl hI h₁ h₂ s
  obtain ⟨e'⟩ := nonempty_transformSg_idealSheaf_iso (pullback.snd f s.localHom)
    (s.isNoetherianSpace_localSpace hS') (isProperHom_snd hf) hI' h₁' h₂'
    (isFlatHom_snd f s.localHom hfl) hs
  exact ⟨e ≪≫ e'⟩

/-- Let `(U, u)` be an étale germ of `(S', p)` and `t : Spec 𝒪_{U,u} ⟶ S'` its morphism.  If `S'` is
regular at `p`, then `Φ_{𝓘_t}^sg` is an equivalence. -/
theorem isEquivalence_germTransformSg_idealSheaf {p : Pts S'} (s : EtaleGerm S' p)
    (hp : p ∈ AlgebraicSpace.regularLocus S') :
    (germTransformSg f f hS' hf hfl hf hfl hI h₁ h₂ s).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_germTransformSg_idealSheaf_iso_shiftFunctor f hS' hf hfl hI h₁ h₂ s
    ((s.isRegularSpace_localSpace_iff hS').2 hp)
  exact Functor.isEquivalence_of_iso e.symm

/-- Let `(U, u)` be an étale germ of `(S', p)` and `t : Spec 𝒪_{U,u} ⟶ S'` its morphism.  If
`𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism and `Φ_{𝓘_t}^sg` is faithful, then `S'` is regular at `p`. -/
theorem mem_regularLocus_of_faithful_germTransformSg_idealSheaf (h : IsIso (structureUnit f))
    {p : Pts S'} (s : EtaleGerm S' p)
    (hF : (germTransformSg f f hS' hf hfl hf hfl hI h₁ h₂ s).Faithful) :
    p ∈ AlgebraicSpace.regularLocus S' := by
  obtain ⟨hI', h₁', h₂', ⟨e⟩⟩ :=
    nonempty_germTransformSg_idealSheaf_iso f hS' hf hfl hI h₁ h₂ s
  have := Functor.Faithful.of_iso e
  exact (s.isRegularSpace_localSpace_iff hS').1
    (isRegularSpace_of_faithful_transformSg_idealSheaf (pullback.snd f s.localHom)
      (s.isNoetherianSpace_localSpace hS') (isProperHom_snd hf) (isFlatHom_snd f s.localHom hfl)
      hI' h₁' h₂' (isIso_structureUnit_snd f s.localHom hf hfl h))

include hS' hf hfl hI h₁ h₂ in
/-- **Proposition 7.5** (`prop:explicit_loci_diagonal`), the locus `fm_sg`: let `f : Y ⟶ S'` be
proper and flat with `S'` Noetherian such that `𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism, and `𝓘` the
ideal sheaf of its diagonal.  Then `fm_sg(𝓘) = reg(S')`.

Source statement: "Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space.
Suppose $f\colon Y \to S$ is a proper Gorenstein morphism of algebraic spaces such that the
canonical morphism $\mathcal{O}_S \to \mathbf{R}f_\ast \mathcal{O}_Y$ is an isomorphism. Denote by
$\mathcal{I}_{\Delta_f}$ the ideal sheaf of the diagonal $\Delta_f \colon Y \to Y\times_S Y$. Then
$\mathcal{I}_{\Delta_f}$ satisfies \Cref{setup:relatively_perfect_adjoint_pair} with respect to $f$
and $f$. Moreover, $\operatorname{fm}_{\operatorname{sg}}(\mathcal{I}_{\Delta_f}) =
\operatorname{FM}_{\operatorname{sg}}(\mathcal{I}_{\Delta_f}) = \operatorname{reg}(S)$."  A
Gorenstein morphism is flat and a quasi-compact quasi-separated quasi-excellent space is Noetherian,
so the statement implies the printed one.  Proposition 1.10 (`introprop:explicit_loci_diagonal`) of
the introduction is the same statement. -/
@[paper Lan26g "prop:explicit_loci_diagonal" "(fully faithful)",
  paper Lan26g "introprop:explicit_loci_diagonal" "(fully faithful)"]
theorem fullyFaithfulLocus_idealSheaf (h : IsIso (structureUnit f)) :
    fullyFaithfulLocus f f (idealSheaf f) = AlgebraicSpace.regularLocus S' := by
  ext p
  rw [mem_fullyFaithfulLocus_iff f f hS' hf hfl hf hfl hI h₁ h₂]
  refine ⟨fun ⟨s, hs⟩ ↦ mem_regularLocus_of_faithful_germTransformSg_idealSheaf f hS' hf hfl hI
    h₁ h₂ h s hs.2, fun hp ↦ ?_⟩
  obtain ⟨s⟩ := EtaleGerm.nonempty S' p
  have := isEquivalence_germTransformSg_idealSheaf f hS' hf hfl hI h₁ h₂ s hp
  exact ⟨s, inferInstance, inferInstance⟩

include hS' hf hfl hI h₁ h₂ in
/-- **Proposition 7.5** (`prop:explicit_loci_diagonal`), the locus `FM_sg`: with the hypotheses of
`fullyFaithfulLocus_idealSheaf`, where the source statement is quoted, `FM_sg(𝓘) = reg(S')`. -/
@[paper Lan26g "prop:explicit_loci_diagonal" "(equivalence)",
  paper Lan26g "introprop:explicit_loci_diagonal" "(equivalence)"]
theorem equivalenceLocus_idealSheaf (h : IsIso (structureUnit f)) :
    equivalenceLocus f f (idealSheaf f) = AlgebraicSpace.regularLocus S' := by
  refine Set.Subset.antisymm ((equivalenceLocus_subset_fullyFaithfulLocus _ _).trans
    (fullyFaithfulLocus_idealSheaf f hS' hf hfl hI h₁ h₂ h).le) fun p hp ↦ ?_
  obtain ⟨s⟩ := EtaleGerm.nonempty S' p
  exact (mem_equivalenceLocus_iff f f hS' hf hfl hf hfl hI h₁ h₂).2
    ⟨s, isEquivalence_germTransformSg_idealSheaf f hS' hf hfl hI h₁ h₂ s hp⟩

end DCAG.SingularityCategory
