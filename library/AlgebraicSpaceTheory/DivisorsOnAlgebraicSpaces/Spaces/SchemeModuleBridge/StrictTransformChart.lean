/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeModuleBridge/StrictTransformChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierComplement
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChangeIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.MoreOnAlgebra.Flat.Blowup
public import SchemeTheory.DeRhamCohomology.RegularSequence.GlobalSmulCenter
public import SchemeTheory.DeRhamCohomology.RegularSequence.ModuleMorphisms
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.MorphismsOfSchemes.Pullback.BigFppfOver
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# The strict transform of a module on a scheme chart

Let `f : Y ⟶ 𝔅` and `b : 𝔅' ⟶ 𝔅` be morphisms of algebraic spaces and `ℳ` a quasi-coherent module on
`Y`.  On a chart `V ×_W W'` of `Y ×_𝔅 𝔅'`, the strict transform of `ℳ` is the strict transform on
schemes of the restriction of `ℳ` to `V`.

## Main definitions

* `AlgebraicGeometry.Space.chartPullbackObj`: the scheme `V ×_W W'`.
* `AlgebraicGeometry.Space.strictTransformBaseChangeChart`: the étale chart `V ×_W W' ⟶ Y ×_𝔅 𝔅'`.

## Main results

* `AlgebraicGeometry.Space.nonempty_strictTransformSheaf_iso_restrictToChart`: the two strict
  transforms are isomorphic on the chart.

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Pullbacks of the underlying presheaves of algebraic spaces (instance search times out
without this shortcut). -/
local instance (priority := high) hasPullback_hom_strictTransformChart
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Z) (g : Y ⟶ Z) : HasPullback f.hom g.hom :=
  HasLimitsOfShape.has_limit _

section Chart

variable {Y 𝔅 𝔅' : AlgebraicSpaces B S hS} (f : Y ⟶ 𝔅) (b : 𝔅' ⟶ 𝔅)
  (cV : SmallEtale B S hS Y.1) {W W' : BigFppfOver B S hS}
  (cW : yoneda.obj W ⟶ 𝔅.1) (cW' : yoneda.obj W' ⟶ 𝔅'.1)
  (p : cV.obj.left ⟶ W) (b₀ : W' ⟶ W)
  (hT : B.Contains (pullback ((BigFppfOver.toScheme B S hS).map p)
    ((BigFppfOver.toScheme B S hS).map b₀)))

/-- The fibre product `V ×_W W'`, as an object of the site. -/
abbrev chartPullbackObj : BigFppfOver B S hS :=
  Over.mk (Y := B.obj hT) (⟨Limits.pullback.fst ((BigFppfOver.toScheme B S hS).map p)
    ((BigFppfOver.toScheme B S hS).map b₀)⟩ ≫ cV.obj.left.hom)

/-- The first projection `V ×_W W' ⟶ V`. -/
abbrev chartPullbackFst : chartPullbackObj cV p b₀ hT ⟶ cV.obj.left :=
  Over.homMk ⟨Limits.pullback.fst _ _⟩ rfl

/-- The second projection `V ×_W W' ⟶ W'`. -/
abbrev chartPullbackSnd : chartPullbackObj cV p b₀ hT ⟶ W' :=
  Over.homMk ⟨Limits.pullback.snd _ _⟩ (by
    apply B.inclusion.map_injective
    have hp := Over.w p
    have hb := Over.w b₀
    change Limits.pullback.snd _ _ ≫ B.inclusion.map W'.hom =
      Limits.pullback.fst _ _ ≫ B.inclusion.map cV.obj.left.hom
    rw [← hb, ← hp, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ B.inclusion.map W.hom) Limits.pullback.condition.symm)

/-- The square of `V ×_W W'` is cartesian. -/
theorem isPullback_chartPullback :
    IsPullback (chartPullbackFst cV p b₀ hT) (chartPullbackSnd cV p b₀ hT) p b₀ :=
  FiniteFreeAlgebra.isPullback_of_isPullback_toScheme (IsPullback.of_hasPullback _ _)

variable {f b cV cW cW' p b₀} in
/-- The morphism `V ×_W W' ⟶ Y ×_𝔅 𝔅'`. -/
abbrev chartPullbackMap (hp : cV.obj.hom ≫ f.hom = yoneda.map p ≫ cW)
    (hb : yoneda.map b₀ ≫ cW = cW' ≫ b.hom) :
    yoneda.obj (chartPullbackObj cV p b₀ hT) ⟶ (strictTransformPullback B S hS f b).1 :=
  Limits.pullback.lift (yoneda.map (chartPullbackFst cV p b₀ hT) ≫ cV.obj.hom)
    (yoneda.map (chartPullbackSnd cV p b₀ hT) ≫ cW') (by
      rw [Category.assoc, hp, Category.assoc, ← hb, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, (isPullback_chartPullback cV p b₀ hT).w])

variable {f b cV cW cW' p b₀} in
/-- If `W'` is the base change of `W` along `b`, then `V ×_W W'` is the base change of `V` along
`Y ×_𝔅 𝔅' ⟶ Y`. -/
theorem isPullback_chartPullbackMap (hp : cV.obj.hom ≫ f.hom = yoneda.map p ≫ cW)
    (hb : yoneda.map b₀ ≫ cW = cW' ≫ b.hom) (hsq : IsPullback (yoneda.map b₀) cW' cW b.hom) :
    IsPullback (chartPullbackMap hT hp hb) (yoneda.map (chartPullbackFst cV p b₀ hT))
      (Limits.pullback.fst f.hom b.hom) cV.obj.hom := by
  have A : IsPullback (yoneda.map (chartPullbackSnd cV p b₀ hT))
      (yoneda.map (chartPullbackFst cV p b₀ hT)) (yoneda.map b₀) (yoneda.map p) :=
    ((isPullback_chartPullback cV p b₀ hT).map yoneda).flip
  refine IsPullback.of_right ?_ (Limits.pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback f.hom b.hom).flip
  have e1 : chartPullbackMap hT hp hb ≫ Limits.pullback.snd f.hom b.hom =
      yoneda.map (chartPullbackSnd cV p b₀ hT) ≫ cW' := Limits.pullback.lift_snd _ _ _
  rw [e1, hp]
  exact A.paste_horiz hsq.flip

variable {f b cV cW cW' p b₀} in
/-- The étale chart `V ×_W W' ⟶ Y ×_𝔅 𝔅'`. -/
abbrev strictTransformBaseChangeChart (hp : cV.obj.hom ≫ f.hom = yoneda.map p ≫ cW)
    (hb : yoneda.map b₀ ≫ cW = cW' ≫ b.hom) (hsq : IsPullback (yoneda.map b₀) cW' cW b.hom) :
    SmallEtale B S hS (strictTransformPullback B S hS f b).1 :=
  ⟨CostructuredArrow.mk (chartPullbackMap hT hp hb),
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (isPullback_chartPullbackMap hT hp hb hsq).flip cV.property⟩

end Chart

/-! ### Criteria on the sections of a chart restriction -/

section Criteria

/-- A morphism of modules on a scheme that is surjective on the sections over affine opens is an
epimorphism. -/
theorem epi_of_surjective_app_isAffineOpen {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (φ.app U)) : Epi φ := by
  apply (SheafOfModules.toSheaf.{u} X.ringCatSheaf).epi_of_epi_map
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (X := X.carrier)
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ)).mp
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨V, hVU, h V hV _, hxV⟩

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1)
  [(chartOpens B S hS U).IsContinuous (Opens.grothendieckTopology (chartScheme U))
    (SmallEtale.topology B S hS X.1)]

/-- If a morphism of modules is surjective on the sections over the affine opens of a chart, then
its restriction to the chart is an epimorphism. -/
theorem epi_pushforward_chartRestrictionSheafHom_map {N N' : Modules.{u, u} B S hS X.1 X.2}
    (φ : N ⟶ N')
    (h : ∀ O : (chartScheme U).Opens, IsAffineOpen O →
      Function.Surjective (φ.val.app (op ((chartOpens B S hS U).obj O)))) :
    Epi ((SheafOfModules.pushforward.{u} (chartRestrictionSheafHom B S hS X.2 U)).map φ) :=
  epi_of_surjective_app_isAffineOpen _ fun O hO ↦ h O hO

/-- If a morphism of modules is injective on the sections over the opens inside `O`, then its
restriction to `O` is a monomorphism. -/
theorem mono_restrictFunctor_pushforward_chartRestrictionSheafHom_map
    {N N' : Modules.{u, u} B S hS X.1 X.2} (φ : N ⟶ N') (O : (chartScheme U).Opens)
    (h : ∀ O' : (chartScheme U).Opens, O' ≤ O →
      Function.Injective (φ.val.app (op ((chartOpens B S hS U).obj O')))) :
    Mono ((Scheme.Modules.restrictFunctor O.ι).map
      ((SheafOfModules.pushforward.{u} (chartRestrictionSheafHom B S hS X.2 U)).map φ)) :=
  DCAG.RegularSequence.mono_of_injective_app _ fun O' ↦
    h _ (O.ι.image_le_opensRange O' |>.trans_eq (Scheme.Opens.opensRange_ι O))

/-- Let each section over an open of a chart that vanishes on the part inside `O` be zero.  Then the
unit of the restriction to `O` is a monomorphism. -/
theorem mono_restrictAdjunction_unit_app_pushforward_chartRestrictionSheafHom
    (N : Modules.{u, u} B S hS X.1 X.2) (O : (chartScheme U).Opens)
    (h : ∀ (O' : (chartScheme U).Opens) (s : N.val.obj (op ((chartOpens B S hS U).obj O'))),
      N.val.map ((chartOpens B S hS U).map (homOfLE (O.ι.image_preimage_le O'))).op s = 0 →
        s = 0) :
    Mono ((Scheme.Modules.restrictAdjunction O.ι).unit.app
      ((SheafOfModules.pushforward.{u} (chartRestrictionSheafHom B S hS X.2 U)).obj N)) :=
  DCAG.RegularSequence.mono_of_injective_app _ fun O' ↦
    (injective_iff_map_eq_zero _).mpr (h O')

end Criteria

/-! ### Points of charts -/

section Points

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The image in the space of a point of a chart is that of its image in another chart. -/
theorem pointsMap_hom_eq_pointOfEtaleChart_chartSchemeMap {C T : SmallEtale B S hS F}
    (g : C ⟶ T) (y : points B S hS (yoneda.obj C.obj.left)) :
    pointsMap B S hS (yoneda.obj C.obj.left) C.obj.hom y =
      pointOfEtaleChart B S hS T (chartSchemeMap g (pointsEquivScheme B S hS C.obj.left y)) := by
  rw [← pointsMap_chart_hom B S hS F g y]
  unfold pointOfEtaleChart
  congr 1
  apply (pointsEquivScheme B S hS T.obj.left).injective
  rw [Equiv.apply_symm_apply]
  exact pointsToScheme_pointsMap_yoneda B S hS _ y

/-- A morphism of charts into an open `O'` of `T` that maps into a smaller open `O''` factors
through `O''`. -/
theorem exists_comp_chartOpens_map_eq {T : SmallEtale B S hS F}
    {O'' O' : (chartScheme T).Opens} (hle : O'' ≤ O') {U'' : SmallEtale B S hS F}
    (i : U'' ⟶ (chartOpens B S hS T).obj O') (hi : ∀ v, O'.ι (chartSchemeMap i v) ∈ O'') :
    ∃ i' : U'' ⟶ (chartOpens B S hS T).obj O'',
      i' ≫ (chartOpens B S hS T).map (homOfLE hle) = i := by
  let iS : chartScheme U'' ⟶ (O' : Scheme.{u}) := chartSchemeMap i
  let h₀ : chartScheme U'' ⟶ O''.toScheme :=
    IsOpenImmersion.lift O''.ι (iS ≫ O'.ι) (by
      rintro _ ⟨v, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hi v)
  have hh₀ : h₀ ≫ O''.ι = iS ≫ O'.ι := IsOpenImmersion.lift_fac _ _ _
  have hw : iS ≫ O'.ι ≫ B.inclusion.map T.obj.left.hom = B.inclusion.map U''.obj.left.hom :=
    congrArg B.inclusion.map (Over.w i.hom.left)
  let hsite : U''.obj.left ⟶ chartOpenOver B S hS T O'' :=
    Over.homMk (ObjectProperty.homMk h₀) (by
      apply B.inclusion.map_injective
      change h₀ ≫ O''.ι ≫ B.inclusion.map T.obj.left.hom = B.inclusion.map U''.obj.left.hom
      rw [← hw, ← Category.assoc, hh₀, Category.assoc])
  have hι : hsite ≫ chartOpenOverι B S hS T O'' = i.hom.left ≫ chartOpenOverι B S hS T O' := by
    apply (BigFppfOver.toScheme B S hS).map_injective
    exact hh₀
  refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk hsite ?_), ?_⟩
  · have hc : yoneda.map i.hom.left ≫ yoneda.map (chartOpenOverι B S hS T O') ≫ T.obj.hom =
        U''.obj.hom := CostructuredArrow.w i.hom
    change yoneda.map hsite ≫ yoneda.map (chartOpenOverι B S hS T O'') ≫ T.obj.hom = U''.obj.hom
    rw [← hc]
    have h1 := congrArg (fun k ↦ yoneda.map k ≫ T.obj.hom) hι
    simp only [Functor.map_comp, Category.assoc] at h1
    exact h1.trans ((congrArg (· ≫ T.obj.hom) (yoneda.map_comp _ _)).trans
      (Category.assoc _ _ _))
  · refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
    apply (BigFppfOver.toScheme B S hS).map_injective
    change h₀ ≫ (chartScheme T).homOfLE hle = iS
    rw [← cancel_mono O'.ι, Category.assoc, Scheme.homOfLE_ι, hh₀]

end Points

/-! ### The quotient by the supported sections -/

section SupportedQuotient

attribute [local instance] pointTopology

variable {X : AlgebraicSpaces B S hS} (T : SmallEtale B S hS X.1)
  (TE : Set (points B S hS X.1)) (G : Modules.{u, u} B S hS X.1 X.2)
  (Oc : (chartScheme T).Opens)

/-- The sections of a submodule are the kernel of the projection to the quotient. -/
private theorem exact_app_cokernel_π {M : Modules.{u, u} B S hS X.1 X.2} (K : M.Submodule)
    (V : SmallEtale B S hS X.1) :
    Function.Exact (K.ι.val.app (op V)) ((cokernel.π K.ι).val.app (op V)) := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := SheafOfModules.instAbelian _
  rw [LinearMap.exact_iff]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    ((ShortComplex.exact_cokernel K.ι).map_of_mono_of_preservesKernel
      (SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) (op V))
      inferInstance inferInstance)).symm

/-- Over the opens outside `TE`, the quotient of `G` by its sections supported on `TE` is injective
on sections. -/
theorem injective_cokernel_π_app_of_le
    (hOc : ∀ t, t ∈ Oc ↔ pointOfEtaleChart B S hS T t ∉ TE)
    (O' : (chartScheme T).Opens) (hO' : O' ≤ Oc) :
    Function.Injective ((cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι).val.app
      (op ((chartOpens B S hS T).obj O'))) := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  obtain ⟨k, rfl⟩ := (exact_app_cokernel_π _ ((chartOpens B S hS T).obj O') t).mp ht
  have hk := (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 TE G _ k.1).mp k.2
  refine eq_zero_of_supportOfSection_eq_empty (F := moduleAddSheaf B S hS X.1 X.2 G) _ k.1
    (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
  have h1 : pointsMap B S hS _ ((chartOpens B S hS T).obj O').obj.hom y ∈ TE := hk hy
  rw [pointsMap_hom_eq_pointOfEtaleChart_chartSchemeMap (chartOpensHom B S hS X T O') y] at h1
  exact (hOc _).mp (hO' (Subtype.prop _)) h1

/-- Let `TE` be closed.  A section of the quotient of `G` by its sections supported on `TE` is zero
if it vanishes outside `TE`. -/
theorem eq_zero_of_cokernel_π_restrict_eq_zero
    (hOc : ∀ t, t ∈ Oc ↔ pointOfEtaleChart B S hS T t ∉ TE) (hTE : IsClosed TE)
    (O' : (chartScheme T).Opens)
    (s : (cokernel (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι).val.obj
      (op ((chartOpens B S hS T).obj O')))
    (hs : (cokernel (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι).val.map
      ((chartOpens B S hS T).map (homOfLE (Oc.ι.image_preimage_le O'))).op s = 0) :
    s = 0 := by
  refine hasNoSectionsSupportedIn_cokernel_supportedSectionsSubmodule B S hS X TE hTE G _ s ?_
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS X TE hTE _ _ s
    fun U'' i hi ↦ ?_
  obtain ⟨i', hi'⟩ := exists_comp_chartOpens_map_eq (Oc.ι.image_preimage_le O') i (fun v ↦ by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    refine ⟨(hOc _).mpr ?_, Subtype.prop _⟩
    have h1 := hi ((pointsEquivScheme B S hS U''.obj.left).symm v)
    simp only [Set.mem_preimage, Set.mem_compl_iff] at h1
    change pointsMap B S hS _ ((chartOpens B S hS T).obj O').obj.hom
      (pointsMap B S hS _ (yoneda.map i.hom.left) _) ∉ TE at h1
    rw [pointsMap_chart_hom B S hS X.1 i,
      pointsMap_hom_eq_pointOfEtaleChart_chartSchemeMap (i ≫ chartOpensHom B S hS X T O'),
      Equiv.apply_symm_apply] at h1
    exact h1)
  have hcomp := (cokernel (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι).val.map_comp_apply
    ((chartOpens B S hS T).map (homOfLE (Oc.ι.image_preimage_le O'))).op i'.op s
  rw [← hi']
  exact hcomp.trans ((congrArg _ hs).trans (map_zero _))

/-- An epimorphism preceded by two isomorphisms is an epimorphism. -/
private theorem epi_iso_hom_comp_iso_hom_comp {C : Type*} [Category C]
    {X₁ X₂ X₃ X₄ : C} (β : X₁ ≅ X₂) (ρ : X₂ ≅ X₃) {π : X₃ ⟶ X₄} (hπ : Epi π) :
    Epi (β.hom ≫ ρ.hom ≫ π) :=
  inferInstance

/-- A functor that maps `π` to a monomorphism maps its composite with two isomorphisms to one. -/
private theorem mono_map_iso_hom_comp_iso_hom_comp {C D : Type*} [Category C]
    [Category D] (F : C ⥤ D) {X₁ X₂ X₃ X₄ : C} (β : X₁ ≅ X₂) (ρ : X₂ ≅ X₃) {π : X₃ ⟶ X₄}
    (hπ : Mono (F.map π)) : Mono (F.map (β.hom ≫ ρ.hom ≫ π)) := by
  rw [F.map_comp, F.map_comp]
  infer_instance

/-- Let `TE` be closed with complement `Oc` on `T`, and let the sections of `G` supported on `TE`
form a quasi-coherent module.  The restriction to `T` of the quotient of `G` by these sections is
the quotient of the restriction of `G` by its sections supported outside `Oc`. -/
private theorem nonempty_cokernel_supportedSectionsι_iso_restrictToChart
    (hOc : ∀ t, t ∈ Oc ↔ pointOfEtaleChart B S hS T t ∉ TE) (hTE : IsClosed TE)
    (hK : IsCartesianOnAffineCharts
      (supportedSectionsSubmodule B S hS X.1 X.2 TE G).toSheafOfModules)
    (hG : IsCartesianOnAffineCharts G) {F : (chartScheme T).Modules}
    (β : F ≅ restrictToChart B S hS X.2 G T) :
    Nonempty (cokernel (Scheme.Modules.supportedSectionsι ((Oc : Set (chartScheme T))ᶜ) F) ≅
      restrictToChart B S hS X.2
        (cokernel (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι) T) := by
  let := isContinuous_chartOpens B S hS _ X.2 T
  let πs := (SheafOfModules.pushforward.{u} (chartRestrictionSheafHom B S hS X.2 T)).map
    (cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι)
  have hepi : Epi πs := epi_pushforward_chartRestrictionSheafHom_map _ _ fun O hO ↦
    surjective_val_app_cokernel_π_of_cartesian _ hK hG _ hO
  have hmono : Mono ((Scheme.Modules.restrictFunctor Oc.ι).map πs) :=
    mono_restrictFunctor_pushforward_chartRestrictionSheafHom_map _ _ Oc
      (injective_cokernel_π_app_of_le _ _ _ Oc hOc)
  have hunit := mono_restrictAdjunction_unit_app_pushforward_chartRestrictionSheafHom T
    (cokernel (supportedSectionsSubmodule B S hS X.1 X.2 TE G).ι) Oc
    (eq_zero_of_cokernel_π_restrict_eq_zero _ _ _ Oc hOc hTE)
  let ρ := restrictToChartIsoPushforward B S hS _ T G
  let q := @CategoryStruct.comp (Scheme.Modules (chartScheme T)) _ _ _ _ β.hom
    (@CategoryStruct.comp (Scheme.Modules (chartScheme T)) _ _ _ _ ρ.hom πs)
  have hq : Epi q := epi_iso_hom_comp_iso_hom_comp β ρ
    (⟨fun g k e ↦ hepi.left_cancellation g k e⟩ : Epi (C := Scheme.Modules (chartScheme T)) πs)
  have hqm : Mono ((Scheme.Modules.restrictFunctor Oc.ι).map q) :=
    mono_map_iso_hom_comp_iso_hom_comp _ β ρ hmono
  obtain ⟨e, -⟩ := @Scheme.Modules.exists_cokernelSupportedSectionsIso_of_compl_eq _ Oc _ rfl
    _ _ q hq hunit hqm
  exact ⟨e ≪≫ (restrictToChartIsoPushforward B S hS _ _ _).symm⟩

end SupportedQuotient

section Comparison

attribute [local instance] pointTopology

variable {Y 𝔅 𝔅' : AlgebraicSpaces B S hS} {f : Y ⟶ 𝔅} {b : 𝔅' ⟶ 𝔅}
  {cV : SmallEtale B S hS Y.1} {W W' : BigFppfOver B S hS}
  {cW : yoneda.obj W ⟶ 𝔅.1} {cW' : yoneda.obj W' ⟶ 𝔅'.1}
  {p : cV.obj.left ⟶ W} {b₀ : W' ⟶ W}
  (hT : B.Contains (pullback ((BigFppfOver.toScheme B S hS).map p)
    ((BigFppfOver.toScheme B S hS).map b₀)))
  (hp : cV.obj.hom ≫ f.hom = yoneda.map p ≫ cW)
  (hb : yoneda.map b₀ ≫ cW = cW' ≫ b.hom) (hsq : IsPullback (yoneda.map b₀) cW' cW b.hom)
  (E : Subfunctor 𝔅'.1) (M : Modules.{u, u} B S hS Y.1 Y.2)
  (E₀ : ((BigFppfOver.toScheme B S hS).obj W').IdealSheafData)

/-- On the chart `V ×_W W'`, the strict transform of a quasi-coherent module `M` is the strict
transform on schemes of the restriction of `M` to `V`.  Here `E₀` is an ideal sheaf on `W'` with the
support of `E`, and the sections supported on the inverse image of `E` form a closed set and a
quasi-coherent module. -/
theorem nonempty_strictTransformSheaf_iso_restrictToChart (hM : M.IsQuasicoherentOnSite)
    (hE₀ : ∀ t : chartScheme (strictTransformBaseChangeChart hT hp hb hsq),
      t ∈ DCAG.StrictTransform.exceptionalPreimage ((BigFppfOver.toScheme B S hS).map p)
        ((BigFppfOver.toScheme B S hS).map b₀) E₀ ↔
      pointOfEtaleChart B S hS (strictTransformBaseChangeChart hT hp hb hsq) t ∈
        exceptionalPreimageSet B S hS f b E)
    (hclosed : IsClosed (exceptionalPreimageSet B S hS f b E))
    (hK : IsCartesianOnAffineCharts (supportedSectionsSubmodule B S hS
      (strictTransformPullback B S hS f b).1 (strictTransformPullback B S hS f b).2
      (exceptionalPreimageSet B S hS f b E)
      ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj
        M)).toSheafOfModules) :
    Nonempty (DCAG.StrictTransform.sheaf ((BigFppfOver.toScheme B S hS).map p)
        ((BigFppfOver.toScheme B S hS).map b₀) E₀ (restrictToChart B S hS Y.2 M cV) ≅
      restrictToChart B S hS (strictTransformPullback B S hS f b).2
        (strictTransformSheaf B S hS f b E M) (strictTransformBaseChangeChart hT hp hb hsq)) := by
  let Oc : (chartScheme (strictTransformBaseChangeChart hT hp hb hsq)).Opens :=
    DCAG.StrictTransform.exceptionalComplement ((BigFppfOver.toScheme B S hS).map p)
      ((BigFppfOver.toScheme B S hS).map b₀) E₀
  have hOc : ∀ t, t ∈ Oc ↔
      pointOfEtaleChart B S hS (strictTransformBaseChangeChart hT hp hb hsq) t ∉
        exceptionalPreimageSet B S hS f b E := fun t ↦ by
    rw [← hE₀ t, DCAG.StrictTransform.exceptionalPreimage_eq_compl, Set.mem_compl_iff,
      not_not]
    rfl
  have h := nonempty_cokernel_supportedSectionsι_iso_restrictToChart _ _ _ Oc hOc hclosed hK
    ((isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS _
      (strictTransformPullback B S hS f b).2 _).mp
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
        (strictTransformPullbackToSource B S hS f b) M hM))
    (chartRestrictionBaseChangeIso B S hS (strictTransformPullbackToSource B S hS f b) M hM
      cV (strictTransformBaseChangeChart hT hp hb hsq) (chartPullbackFst cV p b₀ hT)
      (Limits.pullback.lift_fst _ _ _).symm)
  rw [← DCAG.StrictTransform.exceptionalPreimage_eq_compl ((BigFppfOver.toScheme B S hS).map p)
    ((BigFppfOver.toScheme B S hS).map b₀) E₀] at h
  exact h

end Comparison

end AlgebraicGeometry.Space

end
