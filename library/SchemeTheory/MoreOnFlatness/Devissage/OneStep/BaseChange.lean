/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# Base change of a one-step dévissage

A one-step dévissage of $F/X/S$ over $s$ is carried by a morphism $(S', s') → (S, s)$ of pointed
schemes with $S'$ affine to a one-step dévissage over $s'$ of the inverse image of $F$ on
$X ×_S S'$.

## Main definitions

* `AlgebraicGeometry.OneStepDevissage.pullbackSnd`: the base change of a one-step dévissage
* `AlgebraicGeometry.OneStepDevissage.BaseChangeData`: a one-step dévissage of the base change with
  the morphisms to the given one and their cartesian squares
* `AlgebraicGeometry.OneStepDevissage.baseChange`: the base change with these data

## Main results

* `AlgebraicGeometry.topologicalKrullDim_fiber_eq_of_isPullback`: the dimension of a fibre does not
  change under base change
* `AlgebraicGeometry.topologicalKrullDim_supp_fiber_eq_of_isPullback`: the dimension of the support
  of a module on a fibre does not change under base change

## References

* [Stacks Project, Tag 05H7](https://stacks.math.columbia.edu/tag/05H7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

section FibreDimension

/-- The local dimension of the fibre through `x` at `x`, for a base point equal to the image of `x`.
-/
private theorem topologicalKrullDimAt_fiberHomeo_symm_eq_asFiber {A B : Scheme.{u}} (q : A ⟶ B)
    (s : B) (x : A) (hx : q x = s) :
    topologicalKrullDimAt ↥(q.fiber s) ((q.fiberHomeo s).symm ⟨x, hx⟩) =
      topologicalKrullDimAt ↥(q.fiber (q x)) (q.asFiber x) := by
  rw [topologicalKrullDimAt_fiber_eq_preimage q s, Homeomorph.apply_symm_apply,
    topologicalKrullDimAt_fiber_asFiber_eq_preimage q x]
  exact topologicalKrullDimAt_preimage_congr (q : A → B) hx.symm x hx rfl

/-- In a cartesian square with `f` locally of finite type, the fibre of `f'` over `s'` has the
dimension of the fibre of `f` over the image of `s'`. -/
theorem topologicalKrullDim_fiber_eq_of_isPullback {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (h : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (s' : S') :
    topologicalKrullDim ↥(f'.fiber s') = topologicalKrullDim ↥(f.fiber (g s')) := by
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt,
    topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  have hs : ∀ {A B : Scheme.{u}} (q : A ⟶ B) (t : B),
      (⨆ w : ↥(q.fiber t), topologicalKrullDimAt ↥(q.fiber t) w) =
        ⨆ w : (q : A → B) ⁻¹' {t},
          topologicalKrullDimAt ↥(q.fiber t) ((q.fiberHomeo t).symm w) :=
    fun q t => Equiv.iSup_congr (q.fiberHomeo t) fun _ => by simp
  rw [hs f' s', hs f (g s')]
  refine le_antisymm (iSup_le fun w' => ?_) (iSup_le fun w => ?_)
  · have hw' : f' w'.1 = s' := Set.mem_singleton_iff.mp w'.2
    have hcomm : f (g' w'.1) = g s' := by
      simpa [hw'] using congrArg (fun k : X' ⟶ S => k w'.1) h.w
    refine le_iSup_of_le (⟨g' w'.1, hcomm⟩ : (f : X → S) ⁻¹' {g s'}) (le_of_eq ?_)
    rw [topologicalKrullDimAt_fiberHomeo_symm_eq_asFiber f' s' w'.1 hw',
      topologicalKrullDimAt_fiberHomeo_symm_eq_asFiber f (g s') (g' w'.1) hcomm]
    exact topologicalKrullDimAt_fiber_eq_of_isPullback h w'.1
  · have hw : f w.1 = g s' := Set.mem_singleton_iff.mp w.2
    obtain ⟨x', hx', hs'⟩ := Scheme.exists_preimage_of_isPullback h w.1 s' hw
    have hx's : f' x' = s' := by simpa using hs'
    refine le_iSup_of_le (⟨x', hx's⟩ : (f' : X' → S') ⁻¹' {s'}) (le_of_eq ?_)
    rw [topologicalKrullDimAt_fiberHomeo_symm_eq_asFiber f (g s') w.1 hw,
      topologicalKrullDimAt_fiberHomeo_symm_eq_asFiber f' s' x' hx's,
      topologicalKrullDimAt_fiber_eq_of_isPullback h x', hx']

/-- The dimension of a closed immersion is that of its image. -/
private theorem topologicalKrullDim_eq_of_range_eq {A Y : Scheme.{u}} (j : A ⟶ Y)
    [IsClosedImmersion j] {T : Set Y} (hT : Set.range ⇑j = T) :
    topologicalKrullDim T = topologicalKrullDim A :=
  (IsHomeomorph.topologicalKrullDim_eq _
    (j.isEmbedding.toHomeomorph.trans (.setCongr hT)).isHomeomorph).symm

/-- The fibre of a scheme over a point has the dimension of the scheme. -/
private theorem topologicalKrullDim_fiber_of_subsingleton {A B : Scheme.{u}} [Subsingleton B]
    (q : A ⟶ B) (t : B) : topologicalKrullDim (q.fiber t) = topologicalKrullDim A :=
  IsHomeomorph.topologicalKrullDim_eq _ ((q.fiberHomeo t).trans ((Homeomorph.setCongr
    (Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _)).trans
      (Homeomorph.Set.univ A))).isHomeomorph

/-- In a cartesian square over one-point schemes, the inverse image of the support of a module of
finite type has the dimension of the support. -/
private theorem topologicalKrullDim_preimage_supp_of_isPullback {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (h : IsPullback g' f' f g)
    (hf : LocallyOfFiniteType f) (F : X.Modules) (hF : F.IsFiniteType) (s' : S')
    [Subsingleton S] [Subsingleton S'] :
    topologicalKrullDim (⇑g' ⁻¹' SheafOfModules.supp F) =
      topologicalKrullDim (SheafOfModules.supp F) := by
  let I : X.IdealSheafData :=
    .vanishingIdeal ⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩
  have hi : Set.range ⇑I.subschemeι = SheafOfModules.supp F := by
    exact I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have hi' : Set.range ⇑(pullback.snd I.subschemeι g') = ⇑g' ⁻¹' SheafOfModules.supp F := by
    rw [Scheme.Pullback.range_snd, hi]
  rw [topologicalKrullDim_eq_of_range_eq _ hi', topologicalKrullDim_eq_of_range_eq _ hi,
    ← topologicalKrullDim_fiber_of_subsingleton (pullback.snd I.subschemeι g' ≫ f') s',
    topologicalKrullDim_fiber_eq_of_isPullback
      ((IsPullback.of_hasPullback I.subschemeι g').paste_vert h) s',
    topologicalKrullDim_fiber_of_subsingleton]

/-- Let a cartesian square with `f` locally of finite type be given, and let `F` and `F'` be modules
of finite type on `X` and `X'` such that the support of `F'` is the inverse image of that of `F`.
Then the supports of the restrictions of `F'` to the fibre over `s'` and of `F` to the fibre over
the image of `s'` have the same dimension. -/
theorem topologicalKrullDim_supp_fiber_eq_of_isPullback {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (h : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsFiniteType]
    (F' : X'.Modules) [F'.IsFiniteType]
    (hSupp : SheafOfModules.supp F' = ⇑g' ⁻¹' SheafOfModules.supp F) (s' : S') :
    topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι s')).obj F')) =
      topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F)) := by
  let q : f'.fiber s' ⟶ f.fiber (g s') :=
    pullback.map f' (S'.fromSpecResidueField s') f (S.fromSpecResidueField (g s'))
      g' (Spec.map (g.residueFieldMap s')) g h.w.symm (by simp)
  have hmap : q ≫ f.fiberι (g s') = f'.fiberι s' ≫ g' := pullback.lift_fst _ _ _
  have hF : ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (f.fiberι (g s')).toLRSHom.toShHom F
  have hf : LocallyOfFiniteType (f.fiberToSpecResidueField (g s')) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField (g s'))))
  have hS : SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι s')).obj F') =
      ⇑q ⁻¹' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F) := by
    rw [DCAG.Modules.supp_pullback, DCAG.Modules.supp_pullback, hSupp]
    ext w
    exact iff_of_eq (congrArg (· ∈ SheafOfModules.supp F) (Scheme.apply_eq_of_comp_eq hmap w).symm)
  exact (congrArg (fun T : Set (f'.fiber s') ↦ topologicalKrullDim T) hS).trans
    (topologicalKrullDim_preimage_supp_of_isPullback
      (isPullback_fiberToSpecResidueField_of_isPullback h s') hf _ hF (IsLocalRing.closedPoint _))

end FibreDimension

namespace OneStepDevissage

/-- A base change of a one-step dévissage of `F/X/S` over `s` along a morphism `(S', s') ⟶ (S, s)`
with `S'` affine: a one-step dévissage over `s'` of the inverse image of `F` on `X ×_S S'`, with
morphisms to the closed subscheme and the smooth scheme of the given one and the cartesian squares
of these. -/
structure BaseChangeData {X S S' : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (s : S) (s' : S') (h : S' ⟶ S) (hs : h s' = s)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] [IsAffine S']
    (D : OneStepDevissage f F s) where
  /-- The base change of `f` is again locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType (pullback.snd f h)
  /-- The pullback of `F` is again quasi-coherent. -/
  quasicoherent : ((Scheme.Modules.pullback (pullback.fst f h)).obj F).IsQuasicoherent
  /-- The pullback of `F` is again of finite type. -/
  finiteType : ((Scheme.Modules.pullback (pullback.fst f h)).obj F).IsFiniteType
  /-- The base-changed dévissage. -/
  devissage :
    letI := locallyOfFiniteType
    letI := quasicoherent
    letI := finiteType
    OneStepDevissage (pullback.snd f h)
      ((Scheme.Modules.pullback (pullback.fst f h)).obj F) s'
  /-- The projection of the new smooth scheme to the old one. -/
  pY : devissage.Y ⟶ D.Y
  /-- The projection of the new closed subscheme to the old one. -/
  pZ : devissage.Z ⟶ D.Z
  /-- The smooth scheme is the base change of the old one. -/
  y_square : IsPullback pY devissage.g D.g h
  /-- The closed subscheme is the base change of the old one over the new source. -/
  x_square : IsPullback pZ devissage.i D.i (pullback.fst f h)
  /-- The closed subscheme is the base change of the old one over the new smooth scheme. -/
  z_square : IsPullback pZ devissage.π D.π pY
  /-- The module on the new closed subscheme is the pullback of the old one. -/
  module_eq : devissage.G = (Scheme.Modules.pullback pZ).obj D.G

section PullbackSnd

variable {X S S' : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissage f F s)
  (h : S' ⟶ S)

/-- The morphisms of the closed subscheme `Z ×_Y (Y ×_S S')` to `X` and `S'` agree over `S`. -/
lemma pullback_over_base :
    (pullback.fst D.π (pullback.fst D.g h) ≫ D.i) ≫ f =
      (pullback.snd D.π (pullback.fst D.g h) ≫ pullback.snd D.g h) ≫ h := by
  rw [Category.assoc, D.over_base, pullback.condition_assoc, pullback.condition, Category.assoc]

/-- The closed subscheme `Z ×_Y (Y ×_S S')` is the base change of `Z` to `X ×_S S'`. -/
lemma isPullback_pullback_lift :
    IsPullback (pullback.fst D.π (pullback.fst D.g h))
      (pullback.lift _ _ (D.pullback_over_base h)) D.i (pullback.fst f h) := by
  refine ((IsPullback.of_hasPullback f h).paste_vert_iff (pullback.lift_fst _ _ _).symm).1 ?_
  rw [pullback.lift_snd, D.over_base]
  exact (IsPullback.of_hasPullback D.π _).paste_vert (.of_hasPullback D.g h)

/-- The base change of the isomorphism of `F` with the direct image of the module on `Z`. -/
def pullbackModuleIso :
    (Scheme.Modules.pullback (pullback.fst f h)).obj F ≅
      (Scheme.Modules.pushforward (pullback.lift _ _ (D.pullback_over_base h))).obj
        ((Scheme.Modules.pullback (pullback.fst D.π (pullback.fst D.g h))).obj D.G) :=
  have := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    (D.isPullback_pullback_lift h) D.G
  (Scheme.Modules.pullback (pullback.fst f h)).mapIso D.module_iso ≪≫
    asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
      (D.isPullback_pullback_lift h).w).app D.G)

/-- The closed immersion of `Z ×_Y (Y ×_S S')` in `X ×_S S'` is of finite presentation. -/
lemma finitePresentation_pullback_lift :
    AlgebraicGeometry.FinitePresentation (pullback.lift _ _ (D.pullback_over_base h)) :=
  ⟨MorphismProperty.of_isPullback (D.isPullback_pullback_lift h) D.finite_presentation.1,
    MorphismProperty.of_isPullback (D.isPullback_pullback_lift h) D.finite_presentation.2.1,
    MorphismProperty.of_isPullback (D.isPullback_pullback_lift h) D.finite_presentation.2.2⟩

/-- The base change of a one-step dévissage of `F/X/S` over `s` along a morphism `(S', s') ⟶ (S, s)`
with `S'` affine, a one-step dévissage of the inverse image of `F` on `X ×_S S'`. -/
def pullbackSnd {s' : S'} (hs : h s' = s) [IsAffine S']
    [((Scheme.Modules.pullback (pullback.fst f h)).obj F).IsQuasicoherent]
    [((Scheme.Modules.pullback (pullback.fst f h)).obj F).IsFiniteType] :
    OneStepDevissage (pullback.snd f h) ((Scheme.Modules.pullback (pullback.fst f h)).obj F)
      s' where
  Z := pullback D.π (pullback.fst D.g h)
  Y := pullback D.g h
  i := pullback.lift _ _ (D.pullback_over_base h)
  π := pullback.snd D.π (pullback.fst D.g h)
  g := pullback.snd D.g h
  G := (Scheme.Modules.pullback (pullback.fst D.π (pullback.fst D.g h))).obj D.G
  quasi_coherent_G := DCAG.Modules.isQuasicoherent_pullback _ D.G inferInstance
  finite_type_G := SheafOfModules.pullback_isFiniteType (Scheme.Hom.toLRSHom _).toShHom D.G
  over_base := pullback.lift_snd _ _ _
  affine_X :=
    have := D.affine_X
    have := D.affine_S
    inferInstance
  affine_S := inferInstance
  affine_Z := have := D.affine_S; inferInstance
  affine_Y := have := D.affine_S; inferInstance
  closed_immersion := MorphismProperty.of_isPullback (D.isPullback_pullback_lift h) inferInstance
  finite_presentation := D.finitePresentation_pullback_lift h
  module_iso := D.pullbackModuleIso h
  finite := inferInstance
  smooth := inferInstance
  geometrically_irreducible := inferInstance
  fiber_dimension t' := by
    rw [topologicalKrullDim_fiber_eq_of_isPullback (.of_hasPullback D.g h) t',
      topologicalKrullDim_supp_fiber_eq_of_isPullback (.of_hasPullback f h) F _
        (DCAG.Modules.supp_pullback (pullback.fst f h) F) s', hs]
    exact D.fiber_dimension (h t')

end PullbackSnd

/-- A one-step dévissage has a base change to every pointed affine scheme. -/
@[stacks 05H7]
def baseChange {X S S' : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (s : S) (s' : S') (h : S' ⟶ S) (hs : h s' = s)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] [IsAffine S']
    (D : OneStepDevissage f F s) : BaseChangeData f F s s' h hs D where
  locallyOfFiniteType := inferInstance
  quasicoherent := DCAG.Modules.isQuasicoherent_pullback _ F inferInstance
  finiteType := SheafOfModules.pullback_isFiniteType (Scheme.Hom.toLRSHom _).toShHom F
  devissage :=
    have : ((Scheme.Modules.pullback (pullback.fst f h)).obj F).IsQuasicoherent :=
      DCAG.Modules.isQuasicoherent_pullback (pullback.fst f h) F inferInstance
    have : ((Scheme.Modules.pullback (pullback.fst f h)).obj F).IsFiniteType :=
      SheafOfModules.pullback_isFiniteType (pullback.fst f h).toLRSHom.toShHom F
    D.pullbackSnd h hs
  pY := pullback.fst D.g h
  pZ := pullback.fst D.π (pullback.fst D.g h)
  y_square := .of_hasPullback D.g h
  x_square := D.isPullback_pullback_lift h
  z_square := .of_hasPullback D.π _
  module_eq := rfl

end OneStepDevissage

end AlgebraicGeometry

end
