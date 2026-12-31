/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FinitePresentationFromDenseOpen.lean,
OpenImmersionFromDenseOpen.lean, RelativeDimensionDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageValuativePoint

/-!
# Open subspaces on étale charts

## Main definitions

* `chartOpenOfOpenSubspace`: the open subscheme of an étale chart cut out by an open subspace.

## Main results

* `isRetrocompact_chartOpenOfOpenSubspace`: it is retrocompact if the inclusion of the open subspace
  is quasi-compact.
* `isSchemeTheoreticallyDense_chartOpenOfOpenSubspace`, `dense_chartOpenOfOpenSubspace`: it is
  scheme-theoretically dense, or dense, if the open subspace is.
* `dense_range_pointsMap_ι_of_isSchemeTheoreticallyDense`: a scheme-theoretically dense open
  subspace is dense.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BZ, 0834, 0836
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The image of a quasi-compact open immersion of schemes is retrocompact. -/
private theorem isRetrocompact_opensRange_of_quasiCompact {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] : IsRetrocompact (f.opensRange : Set Y) := by
  intro P hPc hPo
  rw [Scheme.Hom.coe_opensRange, Set.inter_comm, ← Set.image_preimage_eq_inter_range]
  exact (QuasiCompact.isCompact_preimage P hPo hPc).image (by fun_prop)

/-- A scheme-theoretically dense open subscheme is dense. -/
private theorem dense_of_isSchemeTheoreticallyDense {X : Scheme.{u}} (W : X.Opens)
    (hW : Scheme.Opens.IsSchemeTheoreticallyDense W) : Dense (W : Set X) := by
  refine dense_iff_inter_open.mpr fun O hO ⟨x, hx⟩ ↦ ?_
  by_contra hdis
  let U : X.Opens := ⟨O, hO⟩
  have hbot : U.ι ⁻¹ᵁ W = ⊥ := le_antisymm (fun y hy ↦ (hdis ⟨y.1, y.2, hy⟩).elim) bot_le
  have hdom := hW U
  rw [hbot] at hdom
  have : QuasiCompact (⊥ : U.toScheme.Opens).ι := ⟨fun _ _ _ ↦ by
    convert isCompact_empty (X := (⊥ : U.toScheme.Opens).toScheme) using 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun z _ ↦ z.2.elim⟩
  have : Nonempty U.toScheme := ⟨⟨x, hx⟩⟩
  obtain ⟨z⟩ := (IsDominant.denseRange (f := (⊥ : U.toScheme.Opens).ι)).nonempty
  exact z.2.elim

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The map on points of an étale chart is continuous. -/
theorem continuous_pointOfEtaleChart (U : SmallEtale B S hS X) :
    Continuous (pointOfEtaleChart B S hS U) :=
  (continuous_pointsMap B S hS U.obj.hom).comp
    (schemePointsHomeomorph B S hS U.obj.left).symm.continuous

/-- The open subscheme of an étale chart of `X` cut out by an open subspace `V`. -/
noncomputable def chartOpenOfOpenSubspace (V : Subfunctor X) (hV : IsOpenSubspace B S hS V)
    (U : SmallEtale B S hS X) : (etaleChartScheme B S hS U).Opens :=
  ⟨pointOfEtaleChart B S hS U ⁻¹' Set.range (pointsMap B S hS V.toFunctor V.ι),
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS V.ι hV.2).preimage
      (continuous_pointOfEtaleChart B S hS U)⟩

/-- A point of a chart lies in the open subscheme cut out by `V` exactly when its image lies in `V`.
-/
theorem mem_chartOpenOfOpenSubspace_iff (V : Subfunctor X) (hV : IsOpenSubspace B S hS V)
    (U : SmallEtale B S hS X) (u : etaleChartScheme B S hS U) :
    u ∈ chartOpenOfOpenSubspace B S hS V hV U ↔
      pointOfEtaleChart B S hS U u ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) :=
  Iff.rfl

/-- The points of the inverse image of an open subspace are the inverse image of its points. -/
private theorem range_pointsMap_preimage {Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : W ⟶ Z)
    (V : Subfunctor Z) :
    Set.range (pointsMap B S hS (V.preimage p).toFunctor (V.preimage p).ι) =
      pointsMap B S hS W p ⁻¹' Set.range (pointsMap B S hS V.toFunctor V.ι) := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro x ⟨z, rfl⟩
    refine ⟨pointsMap B S hS (V.preimage p).toFunctor (V.fromPreimage p) z, ?_⟩
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.fromPreimage_ι]
  · rintro x ⟨w, hw⟩
    obtain ⟨z, -, hz⟩ :=
      exists_points_of_isPullback B S hS (Subfunctor.isPullback_preimage p V) w x hw
    exact ⟨z, hz⟩

/-- The scheme representing the inverse image of `V` in a chart has the same points in the chart as
this inverse image. -/
private theorem range_pointsMap_yoneda_snd (V : Subfunctor X) (hV : IsOpenSubspace B S hS V)
    (U : SmallEtale B S hS X) :
    Set.range (pointsMap B S hS (yoneda.obj (hV.2.rep.pullback U.1.hom))
        (yoneda.map (hV.2.rep.snd U.1.hom))) =
      Set.range (pointsMap B S hS (V.preimage U.1.hom).toFunctor (V.preimage U.1.hom).ι) := by
  have h : Function.Surjective (pointsMap B S hS (yoneda.obj (hV.2.rep.pullback U.1.hom))
      (preimageIso B S hS V hV.2.rep U.1.hom).hom) := fun y ↦
    ⟨pointsMap B S hS _ (preimageIso B S hS V hV.2.rep U.1.hom).inv y, by
      rw [← pointsMap_comp_apply, Iso.inv_hom_id, pointsMap_id, id_eq]⟩
  rw [← preimageIso_hom_ι B S hS V hV.2.rep U.1.hom, pointsMap_comp, Set.range_comp, h.range_eq,
    Set.image_univ]

/-- The open subscheme of a chart cut out by `V` is the image of the scheme representing the inverse
image of `V`. -/
theorem opensRange_snd_eq_chartOpenOfOpenSubspace (V : Subfunctor X)
    (hV : IsOpenSubspace B S hS V) (U : SmallEtale B S hS X)
    [AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd U.1.hom))] :
    ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd U.1.hom)).opensRange =
      chartOpenOfOpenSubspace B S hS V hV U := by
  have h : Set.range ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd U.1.hom)) =
      pointsEquivScheme B S hS U.1.left ''
        (pointsMap B S hS (yoneda.obj U.1.left) U.1.hom ⁻¹'
          Set.range (pointsMap B S hS V.toFunctor V.ι)) := by
    rw [← range_pointsMap_preimage B S hS U.1.hom V, ← range_pointsMap_yoneda_snd B S hS V hV U]
    exact (image_pointsToScheme_range B S hS _).symm
  refine TopologicalSpace.Opens.ext ?_
  rw [Scheme.Hom.coe_opensRange, h, Equiv.image_eq_preimage_symm]
  exact Set.preimage_preimage

/-- If the inclusion of the open subspace `V` is quasi-compact, then the open subscheme it cuts out
in a chart is retrocompact. -/
theorem isRetrocompact_chartOpenOfOpenSubspace (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hVqc : IsQuasiCompact B S hS V.ι) (W : SmallEtale B S hS Y) :
    IsRetrocompact (chartOpenOfOpenSubspace B S hS V hV W : Set (etaleChartScheme B S hS W)) := by
  have : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd W.1.hom)) := hV.2.property_snd W.1.hom
  have : AlgebraicGeometry.QuasiCompact
      ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd W.1.hom)) :=
    (presheaf_quasiCompact_of_isQuasiCompact B S hS hV.2.rep hVqc).property W.1.hom _ _
      (hV.2.rep.isPullback W.1.hom)
  rw [← opensRange_snd_eq_chartOpenOfOpenSubspace B S hS V hV W]
  exact isRetrocompact_opensRange_of_quasiCompact _

/-- A scheme-theoretically dense open subspace cuts out a scheme-theoretically dense open subscheme
in each chart. -/
theorem isSchemeTheoreticallyDense_chartOpenOfOpenSubspace (V : Subfunctor Y)
    (hV : IsOpenSubspace B S hS V) (hdense : IsSchemeTheoreticallyDense B S hS V)
    (W : SmallEtale B S hS Y) :
    Scheme.Opens.IsSchemeTheoreticallyDense (chartOpenOfOpenSubspace B S hS V hV W) := by
  have hdom (W' : SmallEtale B S hS Y) : IsSchemeTheoreticallyDominant
      ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd W'.1.hom)) :=
    (schemeTheoreticImageSubfunctor_preimage_eq_top_iff B S hS hV.2 W'.1.hom).mp
      ((isSchemeTheoreticallyDense_iff_forall_chart B S hS V).mp hdense W')
  have : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd W.1.hom)) := hV.2.property_snd W.1.hom
  rw [← opensRange_snd_eq_chartOpenOfOpenSubspace B S hS V hV W]
  exact (isSchemeTheoreticallyDense_opensRange_iff_mono _).mpr
    ((forall_mono_c_iff_forall_isSchemeTheoreticallyDominant B S hS hV.2).mpr hdom W)

/-- A dense open subspace cuts out a dense open subscheme in each chart. -/
theorem dense_chartOpenOfOpenSubspace (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hdense : Dense (Set.range (pointsMap B S hS V.toFunctor V.ι))) (W : SmallEtale B S hS Y) :
    Dense (chartOpenOfOpenSubspace B S hS V hV W : Set (etaleChartScheme B S hS W)) :=
  hdense.preimage ((isOpenMap_pointsMap_of_presheafEtale B S hS W.obj.hom W.property).comp
    (schemePointsHomeomorph B S hS W.obj.left).symm.isOpenMap)

/-- A scheme-theoretically dense open subspace of an algebraic space is dense. -/
theorem dense_range_pointsMap_ι_of_isSchemeTheoreticallyDense (hY : IsAlgebraicSpace B S hS Y)
    (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hdense : IsSchemeTheoreticallyDense B S hS V) :
    Dense (Set.range (pointsMap B S hS V.toFunctor V.ι)) := by
  obtain ⟨U, b, hb, hbe⟩ := hY.exists_atlas
  let W : SmallEtale B S hS Y := ⟨CostructuredArrow.mk b, hbe⟩
  have hs : Function.Surjective (pointOfEtaleChart B S hS W) :=
    ((presheafSurjective_iff_isSurjective_yoneda B S hS Y hY U b).mp hb).comp
      (pointsEquivScheme B S hS U).symm.surjective
  exact (hs.denseRange.dense_image (continuous_pointOfEtaleChart B S hS W)
    (dense_of_isSchemeTheoreticallyDense _
      (isSchemeTheoreticallyDense_chartOpenOfOpenSubspace B S hS V hV hdense W))).mono
    (Set.image_subset_iff.mpr fun _ h ↦ h)

/-- The maps on points of a commutative square of étale charts commute. -/
theorem pointOfEtaleChart_map_g {f : X ⟶ Y} (d : ChartDiagram B S hS X Y f)
    (u : etaleChartScheme B S hS d.U) :
    pointOfEtaleChart B S hS d.V ((BigFppfOver.toScheme B S hS).map d.g u) =
      pointsMap B S hS X f (pointOfEtaleChart B S hS d.U u) := by
  have h : (pointsEquivScheme B S hS d.V.obj.left).symm ((BigFppfOver.toScheme B S hS).map d.g u) =
      pointsMap B S hS (yoneda.obj d.U.obj.left) (yoneda.map d.g)
        ((pointsEquivScheme B S hS d.U.obj.left).symm u) := by
    refine (Equiv.symm_apply_eq _).mpr (.trans ?_ (pointsToScheme_pointsMap_yoneda B S hS _ _).symm)
    exact congrArg _ ((pointsEquivScheme B S hS d.U.obj.left).apply_symm_apply u).symm
  exact (congrArg (pointsMap B S hS _ d.V.obj.hom) h).trans
    ((pointsMap_comp_apply B S hS _ _ _).symm.trans
      ((congrArg (fun k ↦ pointsMap B S hS _ k _) d.comm.symm).trans
        (pointsMap_comp_apply B S hS _ _ _)))

end Space

end AlgebraicGeometry
