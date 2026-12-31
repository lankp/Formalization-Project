/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Atlas
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.LiftsOfLimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Schemes

/-!
# Descent to a stage over an affine chart

Let `D` be a cofiltered system of algebraic spaces with affine transition morphisms, `U₀` an affine
object over a stage `D i₀`, `C` the system of its base changes to the later stages and `L` its
limit, the base change of `U₀` to the limit of `D`. Morphisms, schemes of finite presentation and
étaleness over `L` descend to a stage.

## Main results

* `AlgebraicGeometry.Space.AffineChartSystem.exists_hom`,
  `AlgebraicGeometry.Space.AffineChartSystem.exists_baseMap_comp_eq`: morphisms to an algebraic
  space locally of finite presentation.
* `AlgebraicGeometry.Space.AffineChartSystem.exists_isPullback_stage`: objects of finite
  presentation.
* `AlgebraicGeometry.Space.AffineChartSystem.exists_etale_pullback`: étaleness.

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.AffineChartSystem

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange
  isMultiplicative_presheaf_etale

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type u} [Category.{u} I]
  {i₀ : I} {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}

/-! ### The base change of an atlas -/

section Atlas

variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {q : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ Y} {r : Y ⟶ D.obj i₀}
  (C : AffineChartSystem B S hS i₀ D U₀ (q ≫ r))

/-- For `q : U₀ ⟶ Y` over `D i₀`, the morphism from the chart of a stage to the base change of `Y`.
-/
noncomputable def toPullback (j : Over i₀) :
    yoneda.obj (C.siteDiagram.obj j) ⟶ pullback r (D.map j.hom) :=
  pullback.lift (C.baseMap j ≫ q) (C.stageMap j)
    (by rw [Category.assoc]; exact (C.isPullback j).w.symm)

/-- `toPullback` over `Y`. -/
@[reassoc (attr := simp)]
theorem toPullback_fst (j : Over i₀) :
    C.toPullback j ≫ pullback.fst r (D.map j.hom) = C.baseMap j ≫ q :=
  pullback.lift_fst _ _ _

/-- `toPullback` over the stage. -/
@[reassoc (attr := simp)]
theorem toPullback_snd (j : Over i₀) :
    C.toPullback j ≫ pullback.snd r (D.map j.hom) = C.stageMap j :=
  pullback.lift_snd _ _ _

/-- `toPullback` is the base change of `q`. -/
theorem isPullback_toPullback (j : Over i₀) :
    IsPullback (C.baseMap j) (C.toPullback j) q (pullback.fst r (D.map j.hom)) := by
  refine IsPullback.of_bot ?_ (C.toPullback_fst j).symm (IsPullback.of_hasPullback r (D.map j.hom))
  rw [toPullback_snd]
  exact (C.isPullback j).flip

/-- The morphism from the limit of the charts to the base change of `Y` to the limit. -/
noncomputable def LimitBridge.toPullback {C : AffineChartSystem B S hS i₀ D U₀ (q ≫ r)}
    (L : LimitBridge C) : yoneda.obj L.cone.pt ⟶ pullback r (limit.π D i₀) :=
  pullback.lift (L.toBase ≫ q) L.toLimit (by rw [Category.assoc]; exact L.isPullback.w.symm)

/-- `LimitBridge.toPullback` over `Y`. -/
@[reassoc (attr := simp)]
theorem LimitBridge.toPullback_fst {C : AffineChartSystem B S hS i₀ D U₀ (q ≫ r)}
    (L : LimitBridge C) : L.toPullback ≫ pullback.fst r (limit.π D i₀) = L.toBase ≫ q :=
  pullback.lift_fst _ _ _

/-- `LimitBridge.toPullback` over the limit. -/
@[reassoc (attr := simp)]
theorem LimitBridge.toPullback_snd {C : AffineChartSystem B S hS i₀ D U₀ (q ≫ r)}
    (L : LimitBridge C) : L.toPullback ≫ pullback.snd r (limit.π D i₀) = L.toLimit :=
  pullback.lift_snd _ _ _

/-- `LimitBridge.toPullback` is the base change of `q`. -/
theorem LimitBridge.isPullback_toPullback {C : AffineChartSystem B S hS i₀ D U₀ (q ≫ r)}
    (L : LimitBridge C) :
    IsPullback L.toBase L.toPullback q (pullback.fst r (limit.π D i₀)) := by
  refine IsPullback.of_bot ?_ L.toPullback_fst.symm (IsPullback.of_hasPullback r (limit.π D i₀))
  rw [L.toPullback_snd]
  exact L.isPullback.flip

end Atlas

variable {q₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}
  (C : AffineChartSystem B S hS i₀ D U₀ q₀) (L : LimitBridge C)

section Limit

variable [IsCofiltered I]

/-- The base changes of `U₀` form a chart system with a limit in the site. -/
theorem exists_limitBridge (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hconv : SiteContainsBaseChangeLimits B S hS D) (U₀ : BigAffineFppf B S hS)
    (q₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀) :
    ∃ C : AffineChartSystem B S hS i₀ D U₀ q₀, Nonempty (LimitBridge C) :=
  let C := affineChartSystem B S hS i₀ D U₀ q₀ hAffine
  ⟨C, ⟨C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hconv)⟩⟩

/-! ### Morphisms -/

include L in
/-- Let `a : Z ⟶ G` be locally of finite presentation. Two lifts to `Z` of a morphism
`U₀ ⟶ D i₀ ⟶ G` that agree on the limit of the charts agree on the chart of a stage. -/
theorem exists_baseMap_comp_eq {G Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : IsAlgebraicSpace B S hS G) (b : D.obj i₀ ⟶ G) (hZ : IsAlgebraicSpace B S hS Z)
    (a : Z ⟶ G) (ha : IsLocallyOfFinitePresentation B S hS a)
    (f g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ Z)
    (hf : f ≫ a = q₀ ≫ b) (hg : g ≫ a = q₀ ≫ b)
    (hfg : pullback.snd (limit.π D i₀) q₀ ≫ f = pullback.snd (limit.π D i₀) q₀ ≫ g) :
    ∃ j : Over i₀, C.baseMap j ≫ f = C.baseMap j ≫ g := by
  have h : yoneda.map L.toChart ≫ f = yoneda.map L.toChart ≫ g := by
    rw [L.yoneda_map_toChart, ← L.isPullback.isoPullback_hom_snd, Category.assoc, hfg,
      Category.assoc]
  obtain ⟨j, hj⟩ := eventually_eq_homs_of_locallyOfFinitePresentation B S hS hZ hG a ha _ (q₀ ≫ b)
    C.overDiagram L.overCone L.schemeIsLimit C.isAffine_obj L.isAffine_pt f g hf hg h
  exact ⟨j, by rw [← C.yoneda_map_toChart]; exact hj⟩

include L in
/-- Let `a : Z ⟶ D i₀` be locally of finite presentation. A lift to `Z` of the base change of `U₀`
to the limit is defined on the chart of a stage. -/
theorem exists_hom (hD : IsAlgebraicSpace B S hS (D.obj i₀))
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z) (a : Z ⟶ D.obj i₀)
    (ha : IsLocallyOfFinitePresentation B S hS a) (f : pullback (limit.π D i₀) q₀ ⟶ Z)
    (hf : f ≫ a = pullback.fst _ _ ≫ limit.π D i₀) :
    ∃ (j : Over i₀) (g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z),
      g ≫ a = C.stageMap j ≫ D.map j.hom ∧
      (C.isPullback j).lift (pullback.fst _ _ ≫ limit.π D j.left) (pullback.snd _ _)
        (by rw [Category.assoc, limit.w]; exact pullback.condition) ≫ g = f := by
  have hf' : (L.isPullback.isoPullback.hom ≫ f) ≫ a = yoneda.map L.toChart ≫ q₀ := by
    rw [Category.assoc, hf, IsPullback.isoPullback_hom_fst_assoc, L.yoneda_map_toChart,
      L.isPullback.w]
  obtain ⟨j, (g : yoneda.obj (C.siteDiagram.obj j) ⟶ Z), hg, he⟩ :=
    exists_hom_of_locallyOfFinitePresentation B S hS hZ hD a ha _ q₀
      C.overDiagram L.overCone L.schemeIsLimit C.isAffine_obj L.isAffine_pt _ hf'
  have he' : yoneda.map (L.cone.π.app j) ≫ g = L.isPullback.isoPullback.hom ≫ f := he
  refine ⟨j, g, ?_, (cancel_epi L.isPullback.isoPullback.hom).mp ?_⟩
  · exact hg.trans ((congrArg (· ≫ q₀) (C.yoneda_map_toChart j)).trans (C.isPullback j).w.symm)
  · refine Eq.trans ?_ he'
    rw [← Category.assoc]
    refine congrArg (· ≫ g) ((C.isPullback j).hom_ext ?_ ?_)
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
      exact L.toLimit_comp_limitπ j
    · rw [Category.assoc, IsPullback.lift_snd, IsPullback.isoPullback_hom_snd]
      exact (L.baseMap_comp j).symm

/-! ### Objects of finite presentation -/

/-- A scheme of finite presentation over the limit of the charts is the base change of one over the
chart of a stage, which is affine if the scheme is. -/
theorem exists_overPullback_iso (W : BigFppfOver B S hS) (g : W ⟶ L.cone.pt)
    (hg : AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map g)) :
    ∃ (j : Over i₀) (Wj : Over (C.schemeDiagram.obj j)),
      AlgebraicGeometry.FinitePresentation Wj.hom ∧
      (IsAffine ((BigFppfOver.toScheme B S hS).obj W) → IsAffine Wj.left) ∧
      Nonempty (Over.mk ((BigFppfOver.toScheme B S hS).map g) ≅
        (Over.pullback ((BigFppfOver.toScheme B S hS).map (L.cone.π.app j))).obj Wj) := by
  have : ∀ j, IsAffine (C.schemeDiagram.obj j) := C.isAffine_obj
  have : ∀ {j k : Over i₀} (e : j ⟶ k),
      _root_.AlgebraicGeometry.IsAffineHom (C.schemeDiagram.map e) := C.isAffineHom_map
  by_cases hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W)
  · obtain ⟨j, Wj, hWj, hWj', e⟩ := exists_isAffine_model_of_finitePresentation C.schemeDiagram _
      L.schemeIsLimit (Over.mk ((BigFppfOver.toScheme B S hS).map g)) hg hW
    exact ⟨j, Wj, hWj, fun _ ↦ hWj', e⟩
  · obtain ⟨j, Wj, hWj, e⟩ := LimitFPObjectDescent.exists_model_of_finitePresentation
      C.schemeDiagram _ L.schemeIsLimit (Over.mk ((BigFppfOver.toScheme B S hS).map g)) hg
    exact ⟨j, Wj, hWj, fun h ↦ (hW h).elim, e⟩

/-- Let `U₀` be étale over `D i₀`. An object of finite presentation over the limit of the charts is
the base change of an object `V` of finite presentation over a stage, which is affine if the object
is. -/
theorem exists_isPullback_stage
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hq₀ : representableEtale B S hS q₀) (W : BigFppfOver B S hS) (g : W ⟶ L.cone.pt)
    (hg : AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map g)) :
    ∃ (j : Over i₀) (V : BigFppfOver B S hS) (v : yoneda.obj V ⟶ D.obj j.left) (a : W ⟶ V),
      IsFinitePresentation B S hS v ∧
      (IsAffine ((BigFppfOver.toScheme B S hS).obj W) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj V)) ∧
      IsPullback (yoneda.map a) (yoneda.map g ≫ L.toLimit) v (limit.π D j.left) := by
  obtain ⟨j, V₀, hV₀, hV₀aff, ⟨e⟩⟩ := exists_overPullback_iso C L W g hg
  obtain ⟨V, f, a, hf, ⟨eV⟩, ha⟩ := exists_site_pullback_model B S hS (L.cone.π.app j) g V₀ hV₀ e
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj j)) := C.isAffine_obj j
  have := hf.1
  have := hf.2.1
  have := hf.2.2
  refine ⟨j, V, yoneda.map f ≫ C.stageMap j, a,
    isFinitePresentation_of_scheme_chart B S hS (hD j.left) (hQs j.left) V _
      (QuasiCompact.compactSpace_of_compactSpace ((BigFppfOver.toScheme B S hS).map f))
      (quasiSeparatedSpace_of_quasiSeparated ((BigFppfOver.toScheme B S hS).map f)) f
      (C.stageMap j) (MorphismProperty.of_isPullback (C.isPullback j).flip hq₀) hf.1,
    fun hW ↦ ?_, (ha.map yoneda).paste_vert (L.isPullback_stage j).flip⟩
  have : IsAffine
      ((Over.forget ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj j))).obj V₀) := hV₀aff hW
  exact IsAffine.of_isIso ((Over.forget _).mapIso eV).hom

/-! ### Étaleness -/

include L in
/-- Let `U` be the base change of `U₀` to the limit of `D`. A scheme of finite presentation over
`U₀` that is étale over `U` is étale over the chart of a stage. -/
theorem exists_etale_pullback {U : BigFppfOver B S hS} {p : yoneda.obj U ⟶ limit D}
    {q : U ⟶ (BigAffineFppf.inclusion B S hS).obj U₀}
    (hp : IsPullback p (yoneda.map q) (limit.π D i₀) q₀)
    (X : Over ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj U₀)))
    (hX : AlgebraicGeometry.FinitePresentation X.hom)
    [Etale ((Over.pullback ((BigFppfOver.toScheme B S hS).map q)).obj X).hom] :
    ∃ j : Over i₀,
      Etale ((Over.pullback ((BigFppfOver.toScheme B S hS).map (C.toChart j))).obj X).hom := by
  let Q := BigFppfOver.toScheme B S hS
  let φ : L.cone.pt ⟶ U := yoneda.preimage (hp.lift L.toLimit L.toBase L.isPullback.w)
  have hφ : φ ≫ q = L.toChart := yoneda.map_injective (by simp [φ])
  have hL : Etale ((Over.pullback (Q.map L.toChart)).obj X).hom :=
    etale_pullback_of_etale_pullback (Q.map q) (Q.map φ) (Q.map L.toChart)
      (by rw [← Q.map_comp, hφ]) X
  let E := C.overDiagram ⋙ Over.post Q
  let c : Cone E := (Over.post Q).mapCone L.overCone
  have : ∀ j, IsAffine (E.obj j).left := C.isAffine_obj
  have : ∀ {j k : Over i₀} (a : j ⟶ k), _root_.AlgebraicGeometry.IsAffineHom (E.map a).left :=
    C.isAffineHom_map
  have : Etale ((Over.pullback c.pt.hom).obj X).hom := hL
  exact exists_etale_pullback_of_etale_pullback_limit E c L.schemeIsLimit X hX

/-- Let `ω : W₀ ⟶ D i₀` be a morphism from an affine object and `s : R₀ ⟶ W₀` of finite
presentation. If the base change of `s` to the limit is étale, there is a stage over which every
base change of `s` is étale. -/
theorem exists_forall_etale (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hconv : SiteContainsBaseChangeLimits B S hS D) {W₀ : BigAffineFppf B S hS}
    {R₀ W K : BigFppfOver B S hS} (ω : yoneda.obj W₀.obj ⟶ D.obj i₀) (s : R₀ ⟶ W₀.obj)
    (hs : AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map s))
    {a : W ⟶ W₀.obj} {p : yoneda.obj W ⟶ limit D}
    (ha : IsPullback (yoneda.map a) p ω (limit.π D i₀)) {b : K ⟶ R₀} {k : K ⟶ W}
    (hb : IsPullback b k s a) (hk : Etale ((BigFppfOver.toScheme B S hS).map k)) :
    ∃ j : Over i₀, ∀ {V P : BigFppfOver B S hS} (x : V ⟶ W₀.obj) (y : yoneda.obj V ⟶ D.obj j.left),
      yoneda.map x ≫ ω = y ≫ D.map j.hom → ∀ {u : P ⟶ R₀} {v : P ⟶ V},
        IsPullback u v s x → Etale ((BigFppfOver.toScheme B S hS).map v) := by
  let Q := BigFppfOver.toScheme B S hS
  obtain ⟨C, ⟨L⟩⟩ := exists_limitBridge hAffine hconv W₀ ω
  have : Etale ((Over.pullback (Q.map a)).obj (Over.mk (Q.map s))).hom :=
    (prop_snd_iff_of_isPullback (@Etale) (hb.map Q) (IsPullback.of_hasPullback _ _)).mp hk
  obtain ⟨j, hj⟩ := C.exists_etale_pullback L ha.flip (Over.mk (Q.map s)) hs
  refine ⟨j, fun x y h u v hP ↦ (prop_snd_iff_of_isPullback (@Etale) (hP.map Q)
    (IsPullback.of_hasPullback _ _)).mpr ?_⟩
  let ψ := yoneda.preimage ((C.isPullback j).lift y (yoneda.map x) h.symm)
  have hψ : ψ ≫ C.toChart j = x := yoneda.map_injective (by simp [ψ])
  exact etale_pullback_of_etale_pullback (Q.map (C.toChart j)) (Q.map ψ) (Q.map x)
    (by rw [← Q.map_comp, hψ]) (Over.mk (Q.map s))

end Limit

end AlgebraicGeometry.Space.AffineChartSystem
