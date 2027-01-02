/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatPerfection/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPerfection.NoetherianStage
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme

/-!
# Noetherian approximation of a proper flat family

Let `V` be an affine scheme, `f : X ⟶ V` a proper morphism of finite presentation and `ℱ` an
`𝒪_X`-module of finite presentation, flat over `V`. Then `(f, ℱ)` is the base change of such a pair
over a Noetherian scheme.

## Main results

* `AlgebraicGeometry.ProperFlatPerfection.exists_isProper_stage`,
  `AlgebraicGeometry.ProperFlatPerfection.exists_module_stage`,
  `AlgebraicGeometry.ProperFlatPerfection.exists_flat_stage`: properness, modules and flatness
  descend to a stage of a cofiltered limit.
* `AlgebraicGeometry.ProperFlatPerfection.exists_noetherianModel`: the statement above.

## References

* [Stacks Project, Tag 0A1H](https://stacks.math.columbia.edu/tag/0A1H)
* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA)
* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 05LY](https://stacks.math.columbia.edu/tag/05LY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.ProperFlatPerfection

/-- Flatness over the base transports along an isomorphism of the source. -/
theorem isFlatOver_comp_of_iso {X X' S : Scheme.{u}} (e : X' ≅ X) (h : X ⟶ S) (M : X.Modules)
    (hM : IsFlatOver h.toLRSHom.toShHom M) (N : X'.Modules)
    (eN : N ≅ (Scheme.Modules.pullback e.hom).obj M) :
    IsFlatOver (e.hom ≫ h).toLRSHom.toShHom N := fun x ↦
  (flatOverAt_iff_of_iso (e.hom ≫ h) eN x).2
    ((isFlatOverAt_iff_modulePullback_isFlatOverAt e.hom h M x
      (Flat.stalkMap e.hom x)).1 (hM _))

/-- Flatness over the base is invariant under an isomorphism of the base. -/
theorem isFlatOver_comp_iso_iff {X S S' : Scheme.{u}} (h : X ⟶ S) (e : S ⟶ S') [IsIso e]
    (M : X.Modules) [M.IsQuasicoherent] :
    IsFlatOver (h ≫ e).toLRSHom.toShHom M ↔ IsFlatOver h.toLRSHom.toShHom M :=
  isFlatOver_comp_iff_of_etale h e M

/-- The isomorphism of a pullback of `Y ⟶ S_i` along `S ⟶ S_i` with the chosen one, followed by the
projection to `S_j ×_{S_i} Y`, is the map with the given components. -/
private theorem isoPullback_hom_comp_baseChangeCone_π {I : Type u}
    [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) {X : Scheme.{u}} {f : X ⟶ c.pt} {i : I}
    {Y : Scheme.{u}} (p : Y ⟶ D.obj i)
    {g : X ⟶ Y} (hsq : IsPullback g f p (c.π.app i)) (j : Over i)
    {g'' : X ⟶ pullback (D.map j.hom) p}
    (hfst : f ≫ c.π.app j.left = g'' ≫ pullback.fst (D.map j.hom) p)
    (hsnd : g'' ≫ pullback.snd (D.map j.hom) p = g) :
    hsq.flip.isoPullback.hom ≫ (baseChangeCone D c i (Over.mk p)).π.app j = g'' := by
  apply pullback.hom_ext
  · exact (Category.assoc ..).trans ((congrArg (hsq.flip.isoPullback.hom ≫ ·)
      (baseChangeTransition_fst _ _ _ (c.w j.hom) (Over.mk p))).trans
        ((hsq.flip.isoPullback_hom_fst_assoc _).trans hfst))
  · exact (Category.assoc ..).trans ((congrArg (hsq.flip.isoPullback.hom ≫ ·)
      (baseChangeTransition_snd _ _ _ (c.w j.hom) (Over.mk p))).trans
        (hsq.flip.isoPullback_hom_snd.trans hsnd.symm))

section Stages

/-- The base change of `p : Y ⟶ S` along `t : T ⟶ S`, followed by the projection to `T`, is the
projection of `Y ×_S T`. -/
private theorem overPullback_map_homMk_snd {S Y T : Scheme.{u}} (p : Y ⟶ S) (t : T ⟶ S) :
    ((Over.pullback t).map (Over.homMk p (by simp) : Over.mk p ⟶ Over.mk (𝟙 S))).left ≫
      pullback.snd (𝟙 S) t = pullback.snd p t := by
  simp only [Over.pullback]
  exact pullback.lift_snd _ _ _

/-- A module on `Y ×_S T` is flat over `T` along the base change of `p : Y ⟶ S` in schemes over `S`
if and only if it is so along the projection. -/
private theorem isFlatOver_overPullback_map_iff {S Y T : Scheme.{u}} (p : Y ⟶ S) (t : T ⟶ S)
    (M : (pullback p t).Modules) [M.IsQuasicoherent] :
    IsFlatOver ((Over.pullback t).map (Over.homMk p (by simp) :
      Over.mk p ⟶ Over.mk (𝟙 S))).left.toLRSHom.toShHom M ↔
      IsFlatOver (pullback.snd p t).toLRSHom.toShHom M := by
  rw [← overPullback_map_homMk_snd p t]
  exact (isFlatOver_comp_iso_iff _ _ _).symm

/-- If `X = Y ×_S T` with projections `g` and `f`, and the pullback of `G` to `X` is flat over `T`,
then so is its pullback to `Y ×_S T`. -/
private theorem isFlatOver_pullback_snd_of_isPullback {S X Y T : Scheme.{u}} {p : Y ⟶ S}
    {t : T ⟶ S} {g : X ⟶ Y} {f : X ⟶ T} (hsq : IsPullback g f p t) (G : Y.Modules)
    (F : X.Modules) (eG : F ≅ (Scheme.Modules.pullback g).obj G)
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    IsFlatOver (pullback.snd p t).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst p t)).obj G) := by
  let ψ : X ≅ pullback p t := hsq.isoPullback
  have hψ : ψ.inv ≫ g = pullback.fst p t := by simp [ψ]
  have hψ' : ψ.inv ≫ f = pullback.snd p t := by simp [ψ]
  rw [← hψ']
  exact isFlatOver_comp_of_iso ψ.symm f F hF _
    (((Scheme.Modules.pullbackCongr hψ).app G).symm ≪≫
      ((Scheme.Modules.pullbackComp ψ.inv g).app G).symm ≪≫
      (Scheme.Modules.pullback ψ.inv).mapIso eG.symm)

/-- If `F` is the pullback of `F'` along the inverse of `ψ`, and `F'` the pullback of `G` along `π`,
then `F` is the pullback of `G` along `ψ ≫ π`. -/
private def isoPullbackOfIso {X X' Z : Scheme.{u}} (ψ : X ≅ X') (π : X' ⟶ Z) {q : X ⟶ Z}
    (hq : ψ.hom ≫ π = q) (F : X.Modules) (G : Z.Modules)
    (e : (Scheme.Modules.pullback ψ.inv).obj F ≅ (Scheme.Modules.pullback π).obj G) :
    F ≅ (Scheme.Modules.pullback q).obj G :=
  ((Scheme.Modules.pullbackId X).app F).symm ≪≫
    ((Scheme.Modules.pullbackCongr ψ.hom_inv_id).app F).symm ≪≫
    ((Scheme.Modules.pullbackComp ψ.hom ψ.inv).app F).symm ≪≫
    (Scheme.Modules.pullback ψ.hom).mapIso e ≪≫
    (Scheme.Modules.pullbackComp ψ.hom π).app G ≪≫
    (Scheme.Modules.pullbackCongr hq).app G

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i : I, CompactSpace (D.obj i)]
  [∀ i : I, QuasiSeparatedSpace (D.obj i)] (c : Cone D) (hc : IsLimit c)
  {X : Scheme.{u}} (f : X ⟶ c.pt)

include hc in
/-- Let `S = lim S_i`, and let `p : Y ⟶ S_i` be of finite presentation with base change `f : X ⟶ S`.
If `f` is proper, then the base change of `p` to some `S_j` is proper ([Stacks, Tag 081F]). -/
theorem exists_isProper_stage [IsProper f] {i : I} {Y : Scheme.{u}} (p : Y ⟶ D.obj i)
    (hp : FinitePresentation p) {g : X ⟶ Y} (hsq : IsPullback g f p (c.π.app i)) :
    ∃ (j : I) (e : j ⟶ i), IsProper (pullback.fst (D.map e) p) := by
  have : LocallyOfFinitePresentation p := hp.1
  have : QuasiCompact p := hp.2.1
  have : QuasiSeparated p := hp.2.2
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated p
  let X₀ : Over (D.obj i) := Over.mk p
  let Y₀ : Over (D.obj i) := Over.mk (𝟙 (D.obj i))
  let f₀ : X₀ ⟶ Y₀ := Over.homMk p (by simp [X₀, Y₀])
  have : CompactSpace X₀.left := ‹CompactSpace Y›
  have : QuasiSeparatedSpace X₀.left := ‹QuasiSeparatedSpace Y›
  have : CompactSpace Y₀.left := inferInstanceAs (CompactSpace (D.obj i))
  have : QuasiSeparatedSpace Y₀.left := inferInstanceAs (QuasiSeparatedSpace (D.obj i))
  have : LocallyOfFiniteType f₀.left := inferInstanceAs (LocallyOfFiniteType p)
  have key : ∀ {T : Scheme.{u}} (t : T ⟶ D.obj i),
      ((Over.pullback t).map f₀).left ≫ pullback.snd (𝟙 (D.obj i)) t = pullback.snd p t :=
    fun t ↦ overPullback_map_homMk_snd p t
  have hlim : IsProper ((Over.pullback (c.π.app i)).map f₀).left := by
    have h1 : IsProper (pullback.snd p (c.π.app i)) := by
      have : pullback.snd p (c.π.app i) = hsq.isoPullback.inv ≫ f := by simp
      rw [this]; infer_instance
    rw [← key] at h1
    exact (MorphismProperty.cancel_right_of_respectsIso @IsProper _ _).mp h1
  obtain ⟨j, e, hj⟩ := exists_isProper_baseChange_of_isLimit D c i hc X₀ Y₀ f₀
  refine ⟨j, e, ?_⟩
  have h2 : IsProper (pullback.snd p (D.map e)) := by
    rw [← key]; infer_instance
  have : pullback.fst (D.map e) p = (pullbackSymmetry (D.map e) p).hom ≫ pullback.snd p (D.map e) :=
    by simp
  rw [this]; infer_instance

include hc in
/-- Let `S = lim S_i`, and let `p : Y ⟶ S_i` be of finite presentation with base change `f : X ⟶ S`.
Every `𝒪_X`-module of finite presentation is the pullback of one on the base change of `Y` to some
`S_j` ([Stacks, Tag 01ZR]). -/
theorem exists_module_stage {i : I} {Y : Scheme.{u}} (p : Y ⟶ D.obj i)
    (hp : FinitePresentation p) {g : X ⟶ Y} (hsq : IsPullback g f p (c.π.app i))
    (F : X.Modules) [F.IsFinitePresentation] :
    ∃ (j : I) (e : j ⟶ i) (g' : X ⟶ pullback (D.map e) p)
      (Fj : (pullback (D.map e) p).Modules),
      IsPullback g' f (pullback.fst (D.map e) p) (c.π.app j) ∧ Fj.IsFinitePresentation ∧
        Nonempty (F ≅ (Scheme.Modules.pullback g').obj Fj) := by
  have : QuasiCompact p := hp.2.1
  have : QuasiSeparated p := hp.2.2
  let Xp : Over (D.obj i) := Over.mk p
  have : ∀ {j k : Over i} (e : j ⟶ k),
      IsAffineHom ((baseChangeDiagram D i Xp).map e) :=
    fun e ↦ isAffineHom_baseChangeDiagram_map D i Xp e
  have : CompactSpace Xp.left := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace Xp.left := quasiSeparatedSpace_of_quasiSeparated p
  have : ∀ j : Over i, CompactSpace ((baseChangeDiagram D i Xp).obj j) :=
    compactSpace_baseChangeDiagram_obj D i Xp
  have : ∀ j : Over i, QuasiSeparatedSpace ((baseChangeDiagram D i Xp).obj j) :=
    quasiSeparatedSpace_baseChangeDiagram_obj D i Xp
  let ψ : X ≅ pullback (c.π.app i) p := hsq.flip.isoPullback
  let F' : (baseChangeCone D c i Xp).pt.Modules := (Scheme.Modules.pullback ψ.inv).obj F
  have : F'.IsFinitePresentation :=
    DCAG.Modules.isFinitePresentation_pullback ψ.inv F inferInstance
  obtain ⟨j, Fj, hFj, ⟨eF⟩⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_qcqs
      (baseChangeDiagram D i Xp) (baseChangeCone D c i Xp)
      (baseChangeConeIsLimit D hc i Xp) F'
  let π' : pullback (c.π.app i) p ⟶ pullback (D.map j.hom) p :=
    (baseChangeCone D c i Xp).π.app j
  obtain ⟨g'', hg''pb, hg''⟩ :=
    exists_isPullback_transport D c j.hom p f g hsq
  have heq : ψ.hom ≫ π' = g'' :=
    isoPullback_hom_comp_baseChangeCone_π D c p hsq j hg''pb.w.symm hg''
  exact ⟨j.left, j.hom, g'', Fj, hg''pb, hFj, ⟨isoPullbackOfIso ψ π' heq F Fj eF⟩⟩

omit [∀ i : I, QuasiSeparatedSpace (D.obj i)] in
include hc in
/-- Let `S = lim S_i`, and let `p : Y ⟶ S_i` be of finite presentation with base change `f : X ⟶ S`.
If the pullback to `X` of a module `G` of finite presentation on `Y` is flat over `S`, then the
pullback of `G` to the base change of `Y` to some `S_j` is flat over `S_j` ([Stacks, Tag 05LY]). -/
theorem exists_flat_stage {i : I} {Y : Scheme.{u}} (p : Y ⟶ D.obj i)
    (hp : FinitePresentation p) {g : X ⟶ Y} (hsq : IsPullback g f p (c.π.app i))
    (G : Y.Modules) [G.IsFinitePresentation] (F : X.Modules)
    (eG : F ≅ (Scheme.Modules.pullback g).obj G)
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    ∃ (j : I) (e : j ⟶ i), IsFlatOver (pullback.fst (D.map e) p).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.snd (D.map e) p)).obj G) := by
  have : G.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation G
      inferInstance).1
  let X₀ : Over (D.obj i) := Over.mk p
  let Y₀ : Over (D.obj i) := Over.mk (𝟙 (D.obj i))
  let f₀ : X₀ ⟶ Y₀ := Over.homMk p (by simp [X₀, Y₀])
  have hlim : IsFlatOver ((Over.pullback (c.π.app i)).map f₀).left.toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst X₀.hom (c.π.app i))).obj G) :=
    (isFlatOver_overPullback_map_iff p (c.π.app i) _).2
      (isFlatOver_pullback_snd_of_isPullback hsq G F eG hF)
  obtain ⟨j, e, hj⟩ := @eventually_isFlatOver_modulePullback _ _ _ _ D c hc _ _ i X₀ Y₀ hp
    ⟨inferInstanceAs (LocallyOfFinitePresentation (𝟙 _)),
      inferInstanceAs (QuasiCompact (𝟙 _)), inferInstanceAs (QuasiSeparated (𝟙 _))⟩ f₀ G
    ‹G.IsQuasicoherent› ‹G.IsFinitePresentation› hlim
  refine ⟨j, e, ?_⟩
  have h3 := (isFlatOver_overPullback_map_iff p (D.map e)
    ((Scheme.Modules.pullback (pullback.fst p (D.map e))).obj G)).1 hj
  let σ := pullbackSymmetry (D.map e) p
  have hσ : σ.hom ≫ pullback.snd p (D.map e) = pullback.fst (D.map e) p :=
    pullbackSymmetry_hom_comp_snd (D.map e) p
  have hσ' : σ.hom ≫ pullback.fst p (D.map e) = pullback.snd (D.map e) p :=
    pullbackSymmetry_hom_comp_fst (D.map e) p
  have h4 := isFlatOver_comp_of_iso σ (pullback.snd p (D.map e)) _ h3
    ((Scheme.Modules.pullback (pullback.snd (D.map e) p)).obj G)
    (((Scheme.Modules.pullbackCongr hσ').app G).symm ≪≫
      ((Scheme.Modules.pullbackComp σ.hom (pullback.fst p (D.map e))).app G).symm)
  rwa [hσ] at h4

include hc in
/-- Let `S = lim S_i`, `f : X ⟶ S` a proper morphism of finite presentation and `F` an `𝒪_X`-module
of finite presentation, flat over `S`. Then `(f, F)` is the base change of such a pair over some
`S_l`. -/
theorem exists_model_stage [IsProper f] (hf : FinitePresentation f) (F : X.Modules)
    [F.IsFinitePresentation] (hF : IsFlatOver f.toLRSHom.toShHom F) :
    ∃ (l : I) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ D.obj l) (g' : X ⟶ X₀) (F₀ : X₀.Modules),
      IsProper f₀ ∧ FinitePresentation f₀ ∧ F₀.IsFinitePresentation ∧
        IsFlatOver f₀.toLRSHom.toShHom F₀ ∧ IsPullback g' f f₀ (c.π.app l) ∧
          Nonempty (F ≅ (Scheme.Modules.pullback g').obj F₀) := by
  obtain ⟨i, Y, p, g, hp, hsq⟩ :=
    AlgebraicGeometry.LimitFPObjectDescent.exists_isPullback_of_finitePresentation D c hc f hf
  obtain ⟨j, e, hprop⟩ := exists_isProper_stage D c hc f p hp hsq
  obtain ⟨g1, hsq1, -⟩ := exists_isPullback_transport D c e p f g hsq
  have hp1 : FinitePresentation (pullback.fst (D.map e) p) :=
    FinitePresentation.of_isPullback (IsPullback.of_hasPullback (D.map e) p).flip hp
  obtain ⟨k, e2, g2, F2, hsq2, hF2, ⟨eF2⟩⟩ :=
    exists_module_stage D c hc f (pullback.fst (D.map e) p) hp1 hsq1 F
  have hp2 : FinitePresentation (pullback.fst (D.map e2) (pullback.fst (D.map e) p)) :=
    FinitePresentation.of_isPullback
      (IsPullback.of_hasPullback (D.map e2) (pullback.fst (D.map e) p)).flip hp1
  have hprop2 : IsProper (pullback.fst (D.map e2) (pullback.fst (D.map e) p)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (D.map e2) (pullback.fst (D.map e) p)).flip hprop
  obtain ⟨l, e3, hfl⟩ :=
    exists_flat_stage D c hc f (pullback.fst (D.map e2) (pullback.fst (D.map e) p)) hp2 hsq2 F2 F
      eF2 hF
  obtain ⟨g3, hsq3, hg3⟩ := exists_isPullback_transport D c e3
    (pullback.fst (D.map e2) (pullback.fst (D.map e) p)) f g2 hsq2
  refine ⟨l, _, pullback.fst (D.map e3) (pullback.fst (D.map e2) (pullback.fst (D.map e) p)), g3,
    (Scheme.Modules.pullback
      (pullback.snd (D.map e3) (pullback.fst (D.map e2) (pullback.fst (D.map e) p)))).obj F2,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (D.map e3) _).flip hprop2,
    FinitePresentation.of_isPullback (IsPullback.of_hasPullback (D.map e3) _).flip hp2,
    DCAG.Modules.isFinitePresentation_pullback _ F2 hF2, hfl, hsq3, ⟨?_⟩⟩
  exact eF2 ≪≫ (Scheme.Modules.pullbackCongr hg3.symm).app F2 ≪≫
    ((Scheme.Modules.pullbackComp g3 _).app F2).symm

end Stages

/-- Let `V` be an affine scheme, `f : X ⟶ V` a proper morphism of finite presentation and `F` an
`𝒪_X`-module of finite presentation, flat over `V`. Then there are a Noetherian scheme `T`, a
morphism `g : V ⟶ T`, a proper morphism of finite presentation `f₀ : X₀ ⟶ T` with `X = X₀ ×_T V`,
and an `𝒪_{X₀}`-module `F₀` of finite presentation, flat over `T`, with pullback `F`. -/
theorem exists_noetherianModel {V X : Scheme.{u}} [IsAffine V] (f : X ⟶ V) [IsProper f]
    (hf : FinitePresentation f) (F : X.Modules) [F.IsFinitePresentation]
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    ∃ (T X₀ : Scheme.{u}) (_ : IsNoetherian T) (g : V ⟶ T) (f₀ : X₀ ⟶ T) (g' : X ⟶ X₀)
      (F₀ : X₀.Modules), IsProper f₀ ∧ FinitePresentation f₀ ∧ F₀.IsFinitePresentation ∧
        IsFlatOver f₀.toLRSHom.toShHom F₀ ∧ IsPullback g' f f₀ g ∧
          Nonempty (F ≅ (Scheme.Modules.pullback g').obj F₀) := by
  let D := specAdjoinFinsetDiagram Γ(V, ⊤)
  let c : Cone D := (specAdjoinFinsetCone Γ(V, ⊤)).extend V.isoSpec.hom
  have hc : IsLimit c := IsLimit.ofIsoLimit (isLimitSpecAdjoinFinsetCone Γ(V, ⊤))
    (Cone.extendIso (specAdjoinFinsetCone Γ(V, ⊤)) (V.isoSpec.symm : _ ≅ V))
  have : ∀ i, IsNoetherian (D.obj i) := fun i ↦
    isNoetherian_specAdjoinFinsetDiagram_obj Γ(V, ⊤) i
  have : ∀ {i j} (e : i ⟶ j), IsAffineHom (D.map e) := fun e ↦
    isAffineHom_specAdjoinFinsetDiagram_map Γ(V, ⊤) e
  obtain ⟨l, X₀, f₀, g', F₀, h⟩ := exists_model_stage D c hc f hf F hF
  exact ⟨D.obj l, X₀, inferInstance, c.π.app l, f₀, g', F₀, h⟩

end AlgebraicGeometry.ProperFlatPerfection
