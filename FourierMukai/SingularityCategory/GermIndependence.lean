/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.EssentiallyDense
public import FourierMukai.AlgebraicSpace.Localization.EssSurj
public import FourierMukai.AlgebraicSpace.Noetherian
public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.Generators
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.Generators
public import FourierMukai.Perfectness.ClosedFibre
public import FourierMukai.Perfectness.RegularStalk
public import FourierMukai.SingularityCategory.Generators
public import FourierMukai.SingularityCategory.Locus
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSeparated
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
public import StacksFrontier.AlgebraicGeometry.Spaces.IdentityMorphismProperties
public import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.FormalGlueingSpacesGraph

/-!
# The singular Fourier–Mukai loci do not depend on the étale germ

Let `E` be a kernel on `Y₁ ×_{S'} Y₂` as in Setup 4.2 of [Lan26g] and `p` a point of `|S'|`.  The
functor `Φ_{E_s}^sg` on singularity categories, for the morphism `Spec 𝒪_{U,u} ⟶ S'` of an étale
germ `s : (U, u) ⟶ (S', p)`, is fully faithful, respectively an equivalence, for one germ if and
only if it is for all.  The pullback of a classical generator `G₁` of `D^b_coh(Y₁)` generates
`D^b_coh(Y₁ ×_{S'} Spec 𝒪_{U,u})`, so the condition is that the pullback of the cone of the unit at
`G₁` is perfect; this depends only on its restriction to the spectrum of a field over `p`.

## Main results

* `FourierMukai.SingularityCategory.exists_dbCoh_nonempty_retract_pull_fst_localHom`,
  `…triangEnvelope_pull_fst_localHom_eq_top`: the pullback
  `D^b_coh(Y) ⥤ D^b_coh(Y ×_{S'} Spec 𝒪_{U,u})` is essentially dense, and preserves classical
  generators.
* `FourierMukai.SingularityCategory.trW_pull_fst_localHom`: perfectness of the pullback of a cone
  does not depend on the germ.
* `FourierMukai.SingularityCategory.mem_fullyFaithfulLocus_iff_forall`,
  `…mem_equivalenceLocus_iff_forall`: Lemma 5.6 for given classical generators.
* `FourierMukai.SingularityCategory.forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus`,
  `…forall_germ_isEquivalence_iff_mem_equivalenceLocus`: Lemma 5.6.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 5.6.
* [Lan26c, Proposition 1.4]; [GL26, Proposition 9.3]; [Stacks, Tags 03BT, 06QV].

## Tags

Fourier–Mukai locus, étale germ, singularity category, classical generator
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.SingularityCategory

open AlgebraicSpace FourierMukai.BaseChange FourierMukai.IntegralTransform
  FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- Let `f : Y ⟶ S'` be a morphism, `S'` Noetherian and `a : V ⟶ S'` étale from an affine scheme.
Then `V` is Noetherian, and `Y ×_{S'} V ⟶ Y` is étale and separated. -/
theorem isEtale_and_isSeparated_pullback_fst_of_isAffine (hS' : IsNoetherianSpace S')
    {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    {a : Space.yonedaSpace B S hS V ⟶ S'} (ha : IsEtale B S hS a.hom) :
    _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj V) ∧
      IsEtale B S hS (pullback.fst f a).hom ∧ IsSeparated B S hS (pullback.fst f a).hom := by
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
    (exists_atlas_iff_forall_etale B S hS S'.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) S'.2).1
      hS'.2.2 V a.hom (presheaf_etale_of_isEtale B S hS ha)
  exact ⟨{}, isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback f a).flip ha,
    isSeparated_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f a).flip)
      (isSeparated_of_isEtale_of_scheme_isSeparated B S hS S'.1 S'.2 V inferInstance a.hom ha)⟩

/-- Let `f : Y ⟶ S'` be proper with `S'` Noetherian, and let `t : Spec 𝒪_{U,u} ⟶ S'` be the morphism
of an étale germ.  Then every object of `D^b_coh(Y ×_{S'} Spec 𝒪_{U,u})` is a direct summand of the
pullback of an object of `D^b_coh(Y)` ([Lan26c, Proposition 1.4] and [Lan26g, Lemma 4.8]). -/
theorem exists_dbCoh_nonempty_retract_pull_fst_localHom (hS' : IsNoetherianSpace S')
    (hf : IsProperHom f) {p : Pts S'} (s : EtaleGerm S' p) {M : D B S hS (pullback f s.localHom)}
    (hM : DbCoh _ M) :
    ∃ E, DbCoh Y E ∧ Nonempty (Retract M ((pull (pullback.fst f s.localHom)).obj E)) := by
  obtain ⟨V, v, a, e, hV, ha, hsa⟩ := s.exists_isAffine_localHom_eq
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  -- `V` is an affine Noetherian scheme, and `Y ×_{S'} V ⟶ Y` is étale and separated
  obtain ⟨_, het, hsep⟩ := isEtale_and_isSeparated_pullback_fst_of_isAffine f hS' ha
  have hVN : IsNoetherianSpace (Space.yonedaSpace B S hS V) :=
    FourierMukai.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian V
  have hsnd : IsProperHom (pullback.snd f a) := isProperHom_snd hf
  have hW := isNoetherianSpace_of_isProperHom _ hVN hsnd
  -- `Y ×_{S'} Spec 𝒪_{V,v}` is the base change of `Y ×_{S'} V` along `Spec 𝒪_{V,v} ⟶ V`
  let g : pullback f s.localHom ⟶ pullback f a := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ e.hom ≫ stalkHom V v)
    (by rw [Category.assoc, Category.assoc, ← hsa, pullback.condition])
  have hg : g ≫ pullback.fst f a = pullback.fst f s.localHom := pullback.lift_fst _ _ _
  have sq : IsPullback g (pullback.snd _ _ ≫ e.hom) (pullback.snd f a) (stalkHom V v) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f a)
    exact (IsPullback.of_hasPullback f s.localHom).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp [hg]) (by simp) (by simp) (by simp [hsa])
  have hfp : IsFinitePresentation B S hS (pullback.snd f a).hom :=
    isFinitePresentation_of_isFiniteType B S hS (pullback f a).2 (Space.yonedaSpace B S hS V).2 _
      hVN.2.2 hsnd.2.1 (FourierMukai.IntegralTransform.isQuasiSeparated_of_isProper hsnd)
  have := essSurj_pullDbCoh_of_isPullback_stalkHom V v sq hfp
  let F := pullDbCoh g ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip
    (isFlat_stalkHom V v))
  obtain ⟨E, hE, ⟨r⟩⟩ := exists_dbCoh_nonempty_retract_pull hW hY (pullback.fst f a) het hsep
    (F.objPreimage ⟨M, hM⟩).property
  have e₁ : M ≅ (pull g).obj (F.objPreimage ⟨M, hM⟩).obj :=
    ((DbCoh _).ι.mapIso (F.objObjPreimageIso ⟨M, hM⟩)).symm
  refine ⟨E, hE, ⟨((Retract.ofIso e₁).trans (r.map (pull g))).trans (.ofIso ?_)⟩⟩
  exact ((BaseChange.pullComp B S hS g (pullback.fst f a)).app E).symm ≪≫
    eqToIso (congrArg (fun k ↦ (pull k).obj E) hg)

/-- The pullback of an object of `D^b_coh(Y)` to `Y ×_{S'} Spec 𝒪_{U,u}` lies in `D^b_coh`, for the
morphism `Spec 𝒪_{U,u} ⟶ S'` of an étale germ. -/
theorem dbCoh_pull_fst_localHom {p : Pts S'} (s : EtaleGerm S' p) {A : D B S hS Y}
    (hA : DbCoh Y A) : DbCoh _ ((pull (pullback.fst f s.localHom)).obj A) :=
  dbCoh_pull_of_isFlat _ ((isFlat_isStableUnderBaseChange B S hS).of_isPullback
    (IsPullback.of_hasPullback f s.localHom).flip
    s.isFlatHom_localHom) hA

/-- **Pullbacks of classical generators to étale germs.**  Let `f : Y ⟶ S'` be proper with `S'`
Noetherian, and let `t : Spec 𝒪_{U,u} ⟶ S'` be the morphism of an étale germ.  The pullback of a
classical generator of `D^b_coh(Y)` is a classical generator of `D^b_coh(Y ×_{S'} Spec 𝒪_{U,u})`. -/
theorem triangEnvelope_pull_fst_localHom_eq_top (hS' : IsNoetherianSpace S')
    (hf : IsProperHom f) {p : Pts S'} (s : EtaleGerm S' p) {G : D B S hS Y} (hG : DbCoh Y G)
    (hgen : (ObjectProperty.singleton G).triangEnvelope = DbCoh Y) :
    (ObjectProperty.singleton (⟨_, dbCoh_pull_fst_localHom f s hG⟩ :
      (DbCoh (pullback f s.localHom)).FullSubcategory)).triangEnvelope = ⊤ :=
  ObjectProperty.triangEnvelope_singleton_eq_top_of_le _ _
    (ObjectProperty.le_triangEnvelope_singleton_obj (pull (pullback.fst f s.localHom)) hgen.ge
      fun _ hM ↦ exists_dbCoh_nonempty_retract_pull_fst_localHom f hS' hf s hM)

/-- Let `(U, u)` be an étale germ of `(S', p)`.  Every point of `Spec κ(u)` lies over `p`. -/
theorem ptsMap_residueFieldObjectHom_comp_localHom {p : Pts S'} (s : EtaleGerm S' p)
    (q : Pts (Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject s.U s.point))) :
    ptsMap (representedSpaceMap B S hS (residueFieldObjectHom s.U s.point) ≫ s.localHom) q = p := by
  let c : AlgebraicSpace.residueFieldObject s.U s.point ⟶ s.U :=
    residueFieldObjectHom s.U s.point ≫ stalkObjectHom s.U s.point
  have hb : representedSpaceMap B S hS (residueFieldObjectHom s.U s.point) ≫ s.localHom =
      representedSpaceMap B S hS c ≫ s.hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.hom)
      (ObjectProperty.hom_ext _ (yoneda.map_comp _ _).symm))
  obtain ⟨y, rfl⟩ :=
    (pointsEquivScheme B S hS (AlgebraicSpace.residueFieldObject s.U s.point)).symm.surjective q
  rw [hb]
  exact s.ptsMap_representedSpaceMap_comp_hom c y (Scheme.fromSpecResidueField_apply s.point y)

/-- **A common Noetherian cover of two étale germs.**  For étale germs `(U, u)` and `(V, v)` of
`(S', p)` there is a Noetherian algebraic space `Z` with morphisms to `Spec 𝒪_{U,u}` and to
`Spec κ(v)` that agree over `S'`; the second is flat and surjective (Stacks, Tag 06QV).  The proof
takes for `Z` the spectrum of a field (Stacks, Tag 03BT). -/
theorem exists_commonPoint {p : Pts S'} (s t : EtaleGerm S' p) :
    ∃ (Z : AlgebraicSpaces B S hS) (z₁ : Z ⟶ s.localSpace)
      (z₂ : Z ⟶ Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject t.U t.point)),
      z₁ ≫ s.localHom =
          z₂ ≫ representedSpaceMap B S hS (residueFieldObjectHom t.U t.point) ≫ t.localHom ∧
        IsNoetherianSpace Z ∧ IsFlatHom z₂ ∧ IsSurjective B S hS z₂.hom := by
  let b := representedSpaceMap B S hS (residueFieldObjectHom t.U t.point) ≫ t.localHom
  let κ := ((BigFppfOver.toScheme B S hS).obj t.U).residueField t.point
  have hx : ptsMap s.localHom ((pointsEquivScheme B S hS (stalkObject s.U s.point)).symm
      (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point))) =
      p :=
    s.ptsMap_representedSpaceMap_comp_hom _ _ Scheme.fromSpecStalk_closedPoint
  have hy := ptsMap_residueFieldObjectHom_comp_localHom t
    ((pointsEquivScheme B S hS _).symm (IsLocalRing.closedPoint κ))
  obtain ⟨w, -, -⟩ := exists_points_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS
    (IsPullback.of_hasPullback s.localHom b)) _ _ (hx.trans hy.symm)
  obtain ⟨z, -⟩ := Quot.exists_rep w
  let z' : Representative (pullback s.localHom b) := z
  refine ⟨z'.space, z'.hom ≫ pullback.fst _ _, z'.hom ≫ pullback.snd _ _, ?_,
    isNoetherianSpace_space z', ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · exact isFlat_of_fieldCover B S hS _ (Space.yonedaSpace B S hS _).2 κ _ _ (𝟙 _)
      (fun q ↦ ⟨q, congrFun (pointsMap_id B S hS _) q⟩)
      (isFlat_id B S hS (Space.yonedaSpace B S hS _).2) _ _ _ _
  · exact isSurjective_of_fieldCover B S hS _ κ _ _ (𝟙 _)
      (fun q ↦ ⟨q, congrFun (pointsMap_id B S hS _) q⟩) _ _ _ _

/-- **Independence of the étale germ, for a morphism of `D^b_coh`.**  Let `f : Y ⟶ S'` be proper
with `S'` Noetherian, `φ` a morphism of `D^b_coh(Y)`, and `s`, `t` étale germs of `(S', p)`.  If the
pullback of the cone of `φ` to `Y ×_{S'} Spec 𝒪_{U,u}` is perfect, then so is its pullback to
`Y ×_{S'} Spec 𝒪_{V,v}`. -/
theorem trW_pull_fst_localHom (hS' : IsNoetherianSpace S') (hf : IsProperHom f) {p : Pts S'}
    (s t : EtaleGerm S' p) {A A' : D B S hS Y} (φ : A ⟶ A') (hA : DbCoh Y A) (hA' : DbCoh Y A')
    (h : (Perf (pullback f s.localHom)).trW ((pull (pullback.fst f s.localHom)).map φ)) :
    (Perf (pullback f t.localHom)).trW ((pull (pullback.fst f t.localHom)).map φ) := by
  obtain ⟨C, g, k, hT⟩ := Pretriangulated.distinguished_cocone_triangle φ
  have hC : DbCoh Y C := (DbCoh Y).ext_of_isTriangulatedClosed₃ _ hT hA hA'
  have hP (r : EtaleGerm S' p) :=
    perfectProperty_isClosedUnderIsomorphisms (pullback f r.localHom)
  have key (r : EtaleGerm S' p) := (Perf (pullback f r.localHom)).trW_iff_of_distinguished _
    ((pull (pullback.fst f r.localHom)).map_distinguished _ hT)
  have := t.isLocallyNoetherian hS'
  obtain ⟨Z, z₁, z₂, w, hZN, hz, hz'⟩ := exists_commonPoint s t
  exact (key t).2 (Perfectness.perf_pull_fst_of_commonPoint f hf
    (R := ((BigFppfOver.toScheme B S hS).obj t.U).presheaf.stalk t.point) (Iso.refl _) (Iso.refl _)
    (residueFieldObjectHom t.U t.point) ((Category.comp_id _).trans (Category.id_comp _).symm)
    z₁ z₂ w hZN hz hz' (dbCoh_le_dqc _ hC) (dbCoh_pull_fst_localHom f t hC) ((key s).1 h))

section Independence

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)

include hE hE₂ in
/-- The adjunction `Φ_E ⊣ Φ_{E_R}` on `D_qc` of Setup 4.2 ([GL26, Proposition 9.3]). -/
theorem nonempty_transform_adjunction :
    Nonempty (qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
      qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E)) :=
  (FourierMukai.BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS'
    hf₁ hf₂ E hE.isPseudoCoherent hE₂ _ adjZ).1 _ _
    (FourierMukai.BaseChange.transformCompιIso _ _ _ _ _)
    (FourierMukai.BaseChange.transformCompιIso _ _ _ _ _)

section Criterion

variable (adj : qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
    qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E))

include hR₁ hR₂ in
/-- In Setup 4.2 let `G₁` be a classical generator of `D^b_coh(Y₁)` and `s` an étale germ of
`(S', p)`.  Then `Φ_{E_s}^sg` is fully faithful if and only if the pullback of the cone of the unit
`η_{G₁}` to `Y₁ ×_{S'} Spec 𝒪_{U,u}` is perfect. -/
theorem full_and_faithful_germTransformSg_iff {G₁ : D B S hS Y₁} (hG₁ : DbCoh Y₁ G₁)
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) {p : Pts S'}
    (s : EtaleGerm S' p) :
    (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Full ∧
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Faithful ↔
      (Perf _).trW ((pull (pullback.fst f₁ s.localHom)).map
        (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom) := by
  rw [germTransformSg_eq]
  exact full_and_faithful_fibreTransformSg_iff f₁ f₂ s.localHom hS'
    (s.isNoetherianSpace_localSpace hS')
    (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj G₁
    hG₁ (dbCoh_pull_fst_localHom f₁ s hG₁)
    (triangEnvelope_pull_fst_localHom_eq_top f₁ hS' hf₁ s hG₁ hgen₁)

include hE₁ in
/-- In Setup 4.2 let `G₂` be a classical generator of `D^b_coh(Y₂)` and `s` an étale germ of
`(S', p)`.  Then `Φ_{(E_R)_s}^sg` is fully faithful if and only if the pullback of the cone of the
counit `ε_{G₂}` to `Y₂ ×_{S'} Spec 𝒪_{U,u}` is perfect. -/
theorem full_and_faithful_symmGermTransformSg_iff {G₂ : D B S hS Y₂} (hG₂ : DbCoh Y₂ G₂)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) {p : Pts S'}
    (s : EtaleGerm S' p) :
    (symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂ s).Full ∧
        (symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂ s).Faithful ↔
      (Perf _).trW ((pull (pullback.fst f₂ s.localHom)).map
        (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom) :=
  full_and_faithful_symmFibreTransformSg_iff f₁ f₂ s.localHom hS'
    (s.isNoetherianSpace_localSpace hS') (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ E
    hE hE₁ hE₂ adjZ hR₁ hR₂ adj G₂ hG₂ (dbCoh_pull_fst_localHom f₂ s hG₂)
    (triangEnvelope_pull_fst_localHom_eq_top f₂ hS' hf₂ s hG₂ hgen₂)

include hR₁ hR₂ in
/-- In Setup 4.2 let `G_i` be a classical generator of `D^b_coh(Y_i)` and `s` an étale germ of
`(S', p)`.  Then `Φ_{E_s}^sg` is an equivalence if and only if the pullbacks of the cone of the unit
`η_{G₁}` to `Y₁ ×_{S'} Spec 𝒪_{U,u}` and of the cone of the counit `ε_{G₂}` to
`Y₂ ×_{S'} Spec 𝒪_{U,u}` are perfect. -/
theorem isEquivalence_germTransformSg_iff {G₁ : D B S hS Y₁} (hG₁ : DbCoh Y₁ G₁)
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) {G₂ : D B S hS Y₂}
    (hG₂ : DbCoh Y₂ G₂) (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂)
    {p : Pts S'} (s : EtaleGerm S' p) :
    (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).IsEquivalence ↔
      (Perf _).trW ((pull (pullback.fst f₁ s.localHom)).map
          (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom) ∧
        (Perf _).trW ((pull (pullback.fst f₂ s.localHom)).map
          (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom) := by
  rw [germTransformSg_eq]
  exact isEquivalence_fibreTransformSg_iff f₁ f₂ s.localHom hS' (s.isNoetherianSpace_localSpace hS')
    (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj G₁
    hG₁ (dbCoh_pull_fst_localHom f₁ s hG₁)
    (triangEnvelope_pull_fst_localHom_eq_top f₁ hS' hf₁ s hG₁ hgen₁) G₂ hG₂
    (dbCoh_pull_fst_localHom f₂ s hG₂)
    (triangEnvelope_pull_fst_localHom_eq_top f₂ hS' hf₂ s hG₂ hgen₂)

end Criterion

include hS' hf₁ hf₂ hE hE₁ hE₂ hR₁ hR₂ in
/-- In Setup 4.2 the functors `Φ_{E_R}Φ_E` and `Φ_EΦ_{E_R}` preserve `D^b_coh`. -/
theorem dbCoh_transform_comp :
    (∀ A, DbCoh Y₁ A → DbCoh Y₁ ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj).obj
          ((transformOver f₁ f₂ E.obj).obj A))) ∧
      ∀ A, DbCoh Y₂ A → DbCoh Y₂ ((transformOver f₁ f₂ E.obj).obj
        ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
          (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj).obj A)) :=
  have hR := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have hΦ := (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).1
  have hΨ := (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hR hR₁ hR₂).1
  ⟨fun _ hA ↦ hΨ _ (hΦ _ hA), fun _ hA ↦ hΦ _ (hΨ _ hA)⟩

include hE hE₁ hE₂ hR₁ hR₂ in
/-- In Setup 4.2 the composites of `Φ_E` and `Φ_{E_R}`, as functors on `D_qc`, preserve
`D^b_coh`. -/
theorem dbCoh_qcTransform_comp :
    (∀ A : (Dqc Y₁).FullSubcategory, DbCoh Y₁ A.obj →
      DbCoh Y₁ ((qcSymmTransform f₁ f₂ hS' hf₁ hf₂
        (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E)).obj
          ((qcTransform f₁ f₂ hS' hf₁ hf₂ E).obj A)).obj) ∧
      ∀ A : (Dqc Y₂).FullSubcategory, DbCoh Y₂ A.obj →
        DbCoh Y₂ ((qcTransform f₁ f₂ hS' hf₁ hf₂ E).obj ((qcSymmTransform f₁ f₂ hS' hf₁ hf₂
          (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E)).obj A)).obj := by
  have hd := dbCoh_transform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  exact ⟨fun A hA ↦ by simpa only [transform_obj_obj] using hd.1 A.obj hA,
    fun A hA ↦ by simpa only [transform_obj_obj] using hd.2 A.obj hA⟩

include hR₁ hR₂ in
/-- **Independence of the étale germ, for full faithfulness.**  In Setup 4.2 let `G₁` be a classical
generator of `D^b_coh(Y₁)`, and let `s`, `t` be étale germs of `(S', p)`.  If `Φ_{E_s}^sg` is fully
faithful, then so is `Φ_{E_t}^sg`. -/
theorem full_and_faithful_germTransformSg_of_germ {G₁ : D B S hS Y₁}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) {p : Pts S'}
    (s t : EtaleGerm S' p)
    (h : (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Full ∧
      (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Faithful) :
    (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ t).Full ∧
      (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ t).Faithful := by
  have hG₁ : DbCoh Y₁ G₁ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₁
  obtain ⟨adj⟩ := nonempty_transform_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have crit := full_and_faithful_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
    adjZ hR₁ hR₂ adj hG₁ hgen₁ (p := p)
  have hd := dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  exact (crit t).2 (trW_pull_fst_localHom f₁ hS' hf₁ s t _ hG₁
    (hd.1 ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁) ((crit s).1 h))

include hR₁ hR₂ in
/-- **Independence of the étale germ, for equivalences.**  In Setup 4.2 let `G_i` be a classical
generator of `D^b_coh(Y_i)`, and let `s`, `t` be étale germs of `(S', p)`.  If `Φ_{E_s}^sg` is an
equivalence, then so is `Φ_{E_t}^sg`. -/
theorem isEquivalence_germTransformSg_of_germ {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) {p : Pts S'}
    (s t : EtaleGerm S' p)
    (h : (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).IsEquivalence) :
    (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ t).IsEquivalence := by
  have hG₁ : DbCoh Y₁ G₁ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₁
  have hG₂ : DbCoh Y₂ G₂ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₂
  obtain ⟨adj⟩ := nonempty_transform_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have crit := isEquivalence_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ
    hR₁ hR₂ adj hG₁ hgen₁ hG₂ hgen₂ (p := p)
  have hd := dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  obtain ⟨h₁, h₂⟩ := (crit s).1 h
  exact (crit t).2 ⟨trW_pull_fst_localHom f₁ hS' hf₁ s t _ hG₁
      (hd.1 ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁) h₁,
    trW_pull_fst_localHom f₂ hS' hf₂ s t _ (hd.2 ⟨_, dbCoh_le_dqc _ hG₂⟩ hG₂) hG₂ h₂⟩

include hR₁ hR₂ in
/-- **Lemma 5.6** for a given classical generator `G₁` of `D^b_coh(Y₁)`, full faithfulness: a point
`p` of `|S'|` lies in `fm_sg(E)`, that is, `Φ_{E_s}^sg` is fully faithful for some étale germ `s` of
`(S', p)`, if and only if `Φ_{E_s}^sg` is fully faithful for every étale germ `s` of `(S', p)`. -/
theorem mem_fullyFaithfulLocus_iff_forall {G₁ : D B S hS Y₁}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) {p : Pts S'} :
    p ∈ fullyFaithfulLocus f₁ f₂ E.obj ↔
      ∀ s : EtaleGerm S' p, (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Full ∧
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Faithful :=
  (mem_fullyFaithfulLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).trans
    ⟨fun ⟨s, h⟩ t ↦ full_and_faithful_germTransformSg_of_germ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁
        hE₂ adjZ hR₁ hR₂ hgen₁ s t h,
      fun h ↦ (EtaleGerm.nonempty S' p).elim fun s ↦ ⟨s, h s⟩⟩

include hR₁ hR₂ in
/-- **Lemma 5.6** for given classical generators `G_i` of `D^b_coh(Y_i)`, equivalences: a point `p`
of `|S'|` lies in `FM_sg(E)`, that is, `Φ_{E_s}^sg` is an equivalence for some étale germ `s` of
`(S', p)`, if and only if `Φ_{E_s}^sg` is an equivalence for every étale germ `s` of `(S', p)`. -/
theorem mem_equivalenceLocus_iff_forall {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) {p : Pts S'} :
    p ∈ equivalenceLocus f₁ f₂ E.obj ↔
      ∀ s : EtaleGerm S' p,
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).IsEquivalence :=
  (mem_equivalenceLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).trans
    ⟨fun ⟨s, h⟩ t ↦ isEquivalence_germTransformSg_of_germ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
        adjZ hR₁ hR₂ hgen₁ hgen₂ s t h,
      fun h ↦ (EtaleGerm.nonempty S' p).elim fun s ↦ ⟨s, h s⟩⟩

variable (hqe : IsQuasiExcellentSpace S')

include hR₁ hR₂ hqe in
/-- **Lemma 5.6** (`lem:singular_FM_locus_independence`), full faithfulness: in Setup 4.2 let `p` be
a point of `|S'|`.  The functor `Φ_{E_s}^sg` is fully faithful for every étale germ `s` of `(S', p)`
if and only if it is for some étale germ, that is, if `p ∈ fm_sg(E)`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. For any $p\in |S|$, the
following are equivalent, both for full faithfulness and for equivalence: (1) For every \'{e}tale
germ $s\colon (U,u)\to (S,p)$, the base-changed functor $\Phi_{E_{s\circ l_u}}^{\operatorname{sg}}$
is fully faithful (resp.\ an equivalence), where $l_u\colon
\operatorname{Spec}(\mathcal{O}_{U,u})\to U$ is the canonical morphism. (2) There is some \'{e}tale
germ $s\colon (U,u)\to (S,p)$ for which $\Phi_{E_{s\circ l_u}}^{\operatorname{sg}}$ is fully
faithful (resp.\ an equivalence)."  Here `S'` is Noetherian, which follows from the printed
hypotheses (`IsQuasiExcellentSpace.isNoetherianSpace`), and `adjZ` is a choice of the coherator. -/
@[paper Lan26g "lem:singular_FM_locus_independence" "(fully faithful)"]
theorem forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus (p : Pts S') :
    (∀ s : EtaleGerm S' p, (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Full ∧
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Faithful) ↔
      p ∈ fullyFaithfulLocus f₁ f₂ E.obj := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  exact (mem_fullyFaithfulLocus_iff_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
    hgen₁).symm

include hR₁ hR₂ hqe in
/-- **Lemma 5.6** (`lem:singular_FM_locus_independence`), equivalences: in Setup 4.2 let `p` be a
point of `|S'|`.  The functor `Φ_{E_s}^sg` is an equivalence for every étale germ `s` of `(S', p)`
if and only if it is for some étale germ, that is, if `p ∈ FM_sg(E)`.  The source statement is
quoted at `forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus`. -/
@[paper Lan26g "lem:singular_FM_locus_independence" "(equivalence)"]
theorem forall_germ_isEquivalence_iff_mem_equivalenceLocus (p : Pts S') :
    (∀ s : EtaleGerm S' p,
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).IsEquivalence) ↔
      p ∈ equivalenceLocus f₁ f₂ E.obj := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  obtain ⟨G₂, hgen₂⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₂ hf₂
  exact (mem_equivalenceLocus_iff_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
    hgen₁ hgen₂).symm

end Independence

end FourierMukai.SingularityCategory
