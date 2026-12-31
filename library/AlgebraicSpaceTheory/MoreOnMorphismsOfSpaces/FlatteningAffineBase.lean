/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeModuleBridge/FlatteningOverAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FlatteningByBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.SchemeModuleBridge.BlowupOfRepresented
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.SchemeModuleBridge.StrictTransformChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComposition
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemEtalePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenSubspacesOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAllPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentationBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModificationDomination.RepresentableOpen
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.MoreOnFlatness.Flattening.ModuleFlatteningBlowup
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Flattening by blowing up over an affine scheme

## Main results

* `exists_isFlatteningBlowup_of_isAffine`: let `f : X ⟶ T` be a morphism locally of finite
  presentation from a quasi-compact algebraic space to an affine scheme and `F` a quasi-coherent
  module of finite type on `X`. If `F` is flat and of finite presentation over a quasi-compact open
  subset of `T`, then there is a flattening blowup.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 087C
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-! ### Charts over an open subspace of the target -/

section

variable {X A : AlgebraicSpaces B S hS} (f : X ⟶ A) (U : OpenSubspaces B S hS A.1)

/-- The open subscheme of a chart of `A` cut out by `U` maps to `U`. -/
private theorem range_chartOpens_le (V : SmallEtale B S hS A.1) :
    Subfunctor.range ((chartOpens B S hS V).obj
      (chartOpenOfOpenSubspace B S hS U.1 U.2 V)).obj.hom ≤ U.1 := by
  obtain ⟨r, hr⟩ := (factorsThrough_openSubspace_iff_points B S hS A.2
    (isAlgebraicSpace_yoneda B S hS _) U.1 U.2 ((chartOpens B S hS V).obj
      (chartOpenOfOpenSubspace B S hS U.1 U.2 V)).obj.hom).2 (by
    rintro _ ⟨y, rfl⟩
    rw [pointsMap_hom_eq_pointOfEtaleChart_chartSchemeMap (chartOpensHom B S hS A V _) y]
    have h (x : (chartOpenOfOpenSubspace B S hS U.1 U.2 V).toScheme) :
      (chartOpenOfOpenSubspace B S hS U.1 U.2 V).ι x ∈
        chartOpenOfOpenSubspace B S hS U.1 U.2 V := x.2
    exact h _)
  rw [← hr]
  exact (Subfunctor.range_comp_le r U.1.ι).trans (Subfunctor.range_ι _).le

/-- A morphism to the fibre product with a monomorphism is étale if its first component is. -/
private theorem isEtale_lift {E F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {g : F ⟶ H} {i : G ⟶ H}
    [Mono i] {a : E ⟶ F} {b : E ⟶ G} (h : a ≫ g = b ≫ i) (ha : IsEtale B S hS a) :
    IsEtale B S hS (pullback.lift a b h) :=
  isEtale_of_comp_mono B S hS _ (pullback.fst g i) (by rwa [pullback.lift_fst])

/-- The open subscheme of a chart of `A` cut out by `U`, as a chart of `U`. -/
private def openSubspaceChart (V : SmallEtale B S hS A.1) : SmallEtale B S hS U.toSpace.1 :=
  have h : IsEtale B S hS (Subfunctor.lift _ (range_chartOpens_le U V) ≫ U.1.ι) := by
    rw [Subfunctor.lift_ι]
    exact (isEtale_iff_presheaf_of_yoneda B S hS _).2 ((chartOpens B S hS V).obj _).property
  ⟨CostructuredArrow.mk (Subfunctor.lift _ (range_chartOpens_le U V)),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_of_comp_mono B S hS _ _ h)⟩

variable (d : ChartDiagram B S hS X.1 A.1 f.hom)

/-- The open subscheme of the source of a morphism of charts over `U`, as a chart of the restriction
of `X` over `U`. -/
private def restrictOverChart : SmallEtale B S hS (restrictOver f U).1 :=
  have hw : ((chartOpens B S hS d.U).obj ((BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ
      chartOpenOfOpenSubspace B S hS U.1 U.2 d.V)).obj.hom ≫ f.hom =
      (yoneda.map (chartOpenOverRestrict B S hS d.U d.V d.g _) ≫
        (openSubspaceChart U d.V).obj.hom) ≫ U.toSpaceι.hom :=
    (chartOpens_obj_hom_comp B S hS d.U d.V d.g _ d.comm).trans ((Category.assoc _ _ _).trans
      (congrArg (yoneda.map _ ≫ ·) (Subfunctor.lift_ι _ (range_chartOpens_le U d.V)))).symm
  have : Mono U.toSpaceι.hom := inferInstanceAs (Mono U.1.ι)
  ⟨CostructuredArrow.mk (pullback.lift _ _ hw),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_lift hw
      ((isEtale_iff_presheaf_of_yoneda B S hS _).2 ((chartOpens B S hS d.U).obj _).property))⟩

/-- The morphism of charts of the restriction of `f` over `U`. -/
private def restrictOverChartDiagram :
    ChartDiagram B S hS (restrictOver f U).1 U.toSpace.1 (restrictOverHom f U).hom where
  U := restrictOverChart f U d
  V := openSubspaceChart U d.V
  g := chartOpenOverRestrict B S hS d.U d.V d.g _
  comm := pullback.lift_snd _ _ _

variable (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)

include hF

/-- The restriction to the part over `U` of the module `F` on a chart is the module on this part of
the restriction of `F` over `U`. -/
private theorem nonempty_pullback_ι_iso_restrictToChart :
    Nonempty ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ
        chartOpenOfOpenSubspace B S hS U.1 U.2 d.V).ι).obj (chartModule B S hS X.2 F d.U) ≅
      restrictToChart B S hS (restrictOver f U).2
        ((modulePullback B S hS (restrictOverι f U)).obj F) (restrictOverChart f U d)) :=
  ⟨chartRestrictionBaseChangeIso B S hS (restrictOverι f U) F hF d.U (restrictOverChart f U d)
    (chartOpenOverι B S hS d.U _) (pullback.lift_fst _ _ _).symm⟩

/-- If the restriction of `F` over `U` is of finite presentation, then so is the restriction of the
module `F` on a chart to the part over `U`. -/
private theorem isFinitePresentation_pullback_ι_chartModule
    (h : ((modulePullback B S hS (restrictOverι f U)).obj F).IsFinitePresentationOnSite) :
    ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ
      chartOpenOfOpenSubspace B S hS U.1 U.2 d.V).ι).obj
        (chartModule B S hS X.2 F d.U)).IsFinitePresentation := by
  obtain ⟨e⟩ := nonempty_pullback_ι_iso_restrictToChart f U d F hF
  exact DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso e.symm
    (isFinitePresentation_restrictToChart B S hS (restrictOver f U) _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ F hF) h _)

/-- If the restriction of `F` over `U` is flat over `U`, then the restriction of the module `F` on a
chart to the part over `U` is flat over the part of the chart of `A` in `U`. -/
private theorem isFlatOver_pullback_ι_chartModule
    (h : IsFlatOver B S hS (restrictOver f U).2 (restrictOverHom f U).hom
      ((modulePullback B S hS (restrictOverι f U)).obj F)) :
    AlgebraicGeometry.IsFlatOver (((BigFppfOver.toScheme B S hS).map d.g) ∣_
        chartOpenOfOpenSubspace B S hS U.1 U.2 d.V).toLRSHom.toShHom
      ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ
        chartOpenOfOpenSubspace B S hS U.1 U.2 d.V).ι).obj (chartModule B S hS X.2 F d.U)) := by
  obtain ⟨e⟩ := nonempty_pullback_ι_iso_restrictToChart f U d F hF
  exact (AlgebraicGeometry.isFlatOver_iff_of_iso _ e).mpr (h (restrictOverChartDiagram f U d))

end

/-! ### The blowup of a scheme as an algebraic space -/

section

variable (T : BigFppfOver B S hS) (I : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData)

/-- The chart of a scheme by itself is the comparison of points. -/
private theorem pointOfEtaleChart_selfChart (t : (BigFppfOver.toScheme B S hS).obj T) :
    pointOfEtaleChart B S hS (selfChart B S hS T) t = (pointsEquivScheme B S hS T).symm t :=
  congrFun (pointsMap_id B S hS (yoneda.obj T)) _

/-- The blowup of a scheme in an ideal `I` is a blowup of algebraic spaces. -/
private theorem isBlowupAlong_schemeSpaceMap_blowUpObjHom :
    IsBlowupAlong B S hS (closedSubspaceOfIdeal T I) (schemeSpaceMap (blowUpObjHom T I)) := by
  obtain ⟨A', b, hb⟩ := exists_isBlowupAlong (closedSubspaceOfIdeal T I)
  obtain ⟨e, he⟩ := exists_iso_yoneda_blowUpObj_of_isBlowupAlong T I hb
  have h := hb.of_iso_over (ObjectProperty.isoMk _ e : schemeSpace (blowUpObj T I) ≅ A')
  rwa [show (ObjectProperty.isoMk _ e : schemeSpace (blowUpObj T I) ≅ A').hom ≫ b =
    schemeSpaceMap (blowUpObjHom T I) from ObjectProperty.hom_ext _ he] at h

/-- If the zero locus of `I` does not meet the open subscheme of `T` cut out by the open subspace
`U`, then the closed subspace of `I` does not meet `U`. -/
private theorem disjoint_subspacePointSet_closedSubspaceOfIdeal {T} {I}
    (U : OpenSubspaces B S hS (schemeSpace T).1)
    (h : Disjoint (α := Set ((BigFppfOver.toScheme B S hS).obj T))
        (chartOpenOfOpenSubspace B S hS U.1 U.2 (selfChart B S hS T) :
          Set (etaleChartScheme B S hS (selfChart B S hS T)))
      (I.support : Set ((BigFppfOver.toScheme B S hS).obj T))) :
    Disjoint (subspacePointSet B S hS (schemeSpace T).1 U.1)
      (subspacePointSet B S hS (schemeSpace T).1 (closedSubspaceOfIdeal T I).1) := by
  refine Set.disjoint_left.2 fun y hy hyI ↦ ?_
  have hyU : pointsEquivScheme B S hS T y ∈
      chartOpenOfOpenSubspace B S hS U.1 U.2 (selfChart B S hS T) :=
    (mem_chartOpenOfOpenSubspace_iff B S hS U.1 U.2 (selfChart B S hS T) _).2
      (Set.mem_of_eq_of_mem ((pointOfEtaleChart_selfChart T _).trans
        ((pointsEquivScheme B S hS T).symm_apply_apply y)) hy)
  exact Set.disjoint_left.1 h hyU ((subspacePointSet_closedSubspaceOfIdeal T I).le hyI)

end

/-! ### Quasi-coherence of the strict transform -/

/-- Let `b` be a blowup in `Z` and `F` quasi-coherent.  The sections of the pullback of `F`
supported on the exceptional divisor are cartesian on affine étale charts. -/
private theorem isCartesianOnAffineCharts_supportedSections {A X A' : AlgebraicSpaces B S hS}
    (f : X ⟶ A) {b : A' ⟶ A} {Z : ClosedSubspaces B S hS A.1} (hb : IsBlowupAlong B S hS Z b)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    IsCartesianOnAffineCharts (supportedSectionsSubmodule B S hS
      (strictTransformPullback B S hS f b).1 (strictTransformPullback B S hS f b).2
      (exceptionalPreimageSet B S hS f b (Z.1.preimage b.hom))
      ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj
        F)).toSheafOfModules := by
  have hE : IsClosedSubspace B S hS (Z.1.preimage b.hom) := (preimageClosedSubspace b Z).2
  have hE' := exceptionalPreimage_isClosedSubspace B S hS f b _ hE
  have hO : IsQuasiCompact B S hS (openComplement B S hS (Z.1.preimage b.hom)).ι :=
    isQuasiCompact_of_isAffineHom B S hS _ (isOpenSubspace_openComplement B S hS A'.2 _ hE).1 A'.2
      (isAffineHom_ι_openComplement_of_isEffectiveCartierDivisor B S hS A'
        (preimageClosedSubspace b Z) hb.isPullbackDefined)
  refine isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS _ _ _
    (isQuasicoherentOnSite_supportedSectionsSubmodule B S hS _ _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ _ hF)
      (isClosed_exceptionalPreimageSet B S hS f b _ hE)
      (isOpenSubspace_openComplement B S hS (strictTransformPullback B S hS f b).2 _ hE')
      (range_pointsMap_ι_openComplement B S hS _) ?_)
  rw [← openComplement_preimage]
  exact isQuasiCompact_of_isPullback B S hS (Subfunctor.isPullback_preimage _ _) hO

/-! ### The strict transform on a chart -/

section Chart

variable {T : BigFppfOver B S hS} {X : AlgebraicSpaces B S hS} {f : X ⟶ schemeSpace T}
  (I : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) {V : SmallEtale B S hS X.1}
  {p : V.obj.left ⟶ T} (hp : V.obj.hom ≫ f.hom = yoneda.map p ≫ 𝟙 (yoneda.obj T))

/-- The blowup of a scheme and its image in algebraic spaces form a cartesian square. -/
private theorem isPullback_yoneda_map_blowUpObjHom :
    IsPullback (yoneda.map (blowUpObjHom T I)) (𝟙 (yoneda.obj (blowUpObj T I)))
      (𝟙 (yoneda.obj T)) (schemeSpaceMap (blowUpObjHom T I)).hom :=
  .of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- The chart `V ×_T T'` of `X ×_T T'`, for a chart `V` of `X` and the blowup `T'` of `T` in `I`. -/
private abbrev blowupChart :
    SmallEtale B S hS (strictTransformPullback B S hS f (schemeSpaceMap (blowUpObjHom T I))).1 :=
  strictTransformBaseChangeChart (f := f) (b := schemeSpaceMap (blowUpObjHom T I)) (cV := V)
    (cW := 𝟙 (yoneda.obj T)) (cW' := 𝟙 (yoneda.obj (blowUpObj T I))) (p := p)
    (b₀ := blowUpObjHom T I)
    (Scheme.size_pullback_lt _ _ V.obj.left.left.property (blowUpObj T I).left.property) hp
    (isPullback_yoneda_map_blowUpObjHom I).w (isPullback_yoneda_map_blowUpObjHom I)

/-- The morphism of charts `V ×_T T' ⟶ T'`. -/
private abbrev blowupChartDiagram :
    ChartDiagram B S hS (strictTransformPullback B S hS f (schemeSpaceMap (blowUpObjHom T I))).1
      (schemeSpace (blowUpObj T I)).1
      (strictTransformPullbackToBlowUp B S hS f (schemeSpaceMap (blowUpObjHom T I))).hom where
  U := blowupChart I hp
  V := selfChart B S hS (blowUpObj T I)
  g := chartPullbackSnd V p (blowUpObjHom T I)
    (Scheme.size_pullback_lt _ _ V.obj.left.left.property (blowUpObj T I).left.property)
  comm := pullback.lift_snd _ _ _

/-- A point of the chart `V ×_T T'` lies on the exceptional divisor if and only if its image in
`X ×_T T'` does. -/
private theorem mem_exceptionalPreimage_iff (t : chartScheme (blowupChart I hp)) :
    t ∈ DCAG.StrictTransform.exceptionalPreimage ((BigFppfOver.toScheme B S hS).map p)
        ((BigFppfOver.toScheme B S hS).map (blowUpObjHom T I)) (exceptionalIdeal I) ↔
      pointOfEtaleChart B S hS (blowupChart I hp) t ∈
        exceptionalPreimageSet B S hS f (schemeSpaceMap (blowUpObjHom T I))
          ((closedSubspaceOfIdeal T I).1.preimage (schemeSpaceMap (blowUpObjHom T I)).hom) := by
  have hs : ((exceptionalIdeal I).support : Set (AlgebraicGeometry.blowUp I)) =
      AlgebraicGeometry.blowUpToBase I ⁻¹' I.support :=
    congrArg _ (Scheme.IdealSheafData.support_comap _ _)
  have hg := (pointOfEtaleChart_selfChart (blowUpObj T I) _).symm.trans
    (pointOfEtaleChart_map_g B S hS (blowupChartDiagram I hp) t)
  rw [exceptionalPreimageSet_eq_preimage, range_pointsMap_preimage_ι]
  refine (Set.ext_iff.mp hs _).trans (.trans ?_
    (Set.ext_iff.mp (subspacePointSet_closedSubspaceOfIdeal T I) _).symm)
  refine Iff.of_eq (congrArg
    (fun z : (BigFppfOver.toScheme B S hS).obj T ↦ z ∈ I.support) ?_)
  exact ((congrArg (fun z ↦ pointsEquivScheme B S hS T
    (pointsMap B S hS _ (schemeSpaceMap (blowUpObjHom T I)).hom z)) hg.symm).trans
      ((pointsToScheme_pointsMap_yoneda B S hS _ _).trans
        (congrArg _ ((pointsEquivScheme B S hS _).apply_symm_apply _)))).symm

variable (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)

include hF

/-- On the chart `V ×_T T'`, the strict transform of `F` is the strict transform of the module `F`
on `V`. -/
private theorem nonempty_strictTransformSheaf_iso :
    Nonempty (DCAG.StrictTransform.sheaf ((BigFppfOver.toScheme B S hS).map p)
        (AlgebraicGeometry.blowUpToBase I) (exceptionalIdeal I) (chartModule B S hS X.2 F V) ≅
      restrictToChart B S hS
        (strictTransformPullback B S hS f (schemeSpaceMap (blowUpObjHom T I))).2
        (strictTransformSheaf B S hS f (schemeSpaceMap (blowUpObjHom T I))
          ((closedSubspaceOfIdeal T I).1.preimage (schemeSpaceMap (blowUpObjHom T I)).hom) F)
        (blowupChart I hp)) :=
  let := isContinuous_chartOpens B S hS _
    (strictTransformPullback B S hS f (schemeSpaceMap (blowUpObjHom T I))).2 (blowupChart I hp)
  nonempty_strictTransformSheaf_iso_restrictToChart (f := f)
    (b := schemeSpaceMap (blowUpObjHom T I)) (cW' := 𝟙 (yoneda.obj (blowUpObj T I)))
    (b₀ := blowUpObjHom T I) _ hp _ _ _ F (exceptionalIdeal I) hF
    (mem_exceptionalPreimage_iff I hp)
    (isClosed_exceptionalPreimageSet B S hS f _ _
      (preimageClosedSubspace (schemeSpaceMap (blowUpObjHom T I)) (closedSubspaceOfIdeal T I)).2)
    (isCartesianOnAffineCharts_supportedSections f
      (isBlowupAlong_schemeSpaceMap_blowUpObjHom T I) F hF)

include hp

/-- Let the chart `V` cover `X`.  If the strict transform of the module `F` on `V` is flat over `T'`
and of finite presentation, then so is the strict transform of `F`. -/
private theorem isFinitePresentationOnSite_and_isFlatOver_strictTransformSheaf
    (hV : IsSurjective B S hS V.obj.hom)
    (hfp : (DCAG.StrictTransform.sheaf ((BigFppfOver.toScheme B S hS).map p)
      (AlgebraicGeometry.blowUpToBase I) (exceptionalIdeal I)
        (chartModule B S hS X.2 F V)).IsFinitePresentation)
    (hflat : AlgebraicGeometry.IsFlatOver (pullback.snd ((BigFppfOver.toScheme B S hS).map p)
        (AlgebraicGeometry.blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf ((BigFppfOver.toScheme B S hS).map p)
        (AlgebraicGeometry.blowUpToBase I) (exceptionalIdeal I) (chartModule B S hS X.2 F V))) :
    (strictTransformSheaf B S hS f (schemeSpaceMap (blowUpObjHom T I))
        ((closedSubspaceOfIdeal T I).1.preimage (schemeSpaceMap (blowUpObjHom T I)).hom)
        F).IsFinitePresentationOnSite ∧
      IsFlatOver B S hS (strictTransformPullback B S hS f (schemeSpaceMap (blowUpObjHom T I))).2
        (strictTransformPullbackToBlowUp B S hS f (schemeSpaceMap (blowUpObjHom T I))).hom
        (strictTransformSheaf B S hS f (schemeSpaceMap (blowUpObjHom T I))
          ((closedSubspaceOfIdeal T I).1.preimage (schemeSpaceMap (blowUpObjHom T I)).hom) F) := by
  have hP := (strictTransformPullback B S hS f (schemeSpaceMap (blowUpObjHom T I))).2
  obtain ⟨e⟩ := nonempty_strictTransformSheaf_iso I hp F hF
  have hqc : (strictTransformSheaf B S hS f (schemeSpaceMap (blowUpObjHom T I))
      ((closedSubspaceOfIdeal T I).1.preimage (schemeSpaceMap (blowUpObjHom T I)).hom)
      F).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_cokernel_of_cartesian _
      (isCartesianOnAffineCharts_supportedSections f
        (isBlowupAlong_schemeSpaceMap_blowUpObjHom T I) F hF)
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS _ hP _
        (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ _ hF))
  have hs : IsSurjective B S hS (blowupChart I hp).obj.hom :=
    surjective_pointsMap_of_isPullback B S hS (isPullback_chartPullbackMap (f := f)
      (b := schemeSpaceMap (blowUpObjHom T I)) _ hp (isPullback_yoneda_map_blowUpObjHom I).w
        (isPullback_yoneda_map_blowUpObjHom I)).flip hV
  have hover := (isFinitePresentation_restrictToChart_iff B S hS _ _ hqc (blowupChart I hp)).mp
    (DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso e hfp)
  refine ⟨SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation _
    (h := (DCAG.SheafOfModules.isFinitePresentation_iff_exists_cover_isFinitePresentation _).2
      ⟨PUnit, fun _ ↦ blowupChart I hp, SmallEtale.coversTop_of_isSurjective B S hS _ hP _ hs,
        fun _ ↦ hover⟩), isFlatOver_of_forall_isFlatOverAtPoint B S hS _ _ hqc fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hs x
  refine ⟨blowupChartDiagram I hp, pointsEquivScheme B S hS _ y, by simp, ?_⟩
  exact (AlgebraicGeometry.isFlatOver_iff_of_iso _ e).mp hflat _

end Chart

/-! ### The theorem over an affine scheme -/

/-- Let `T` and the chart `V` of `X` be affine.  There is an ideal of finite type on `T` with zero
locus disjoint from `U` such that the strict transform of the module `F` on `V` with respect to its
blowup is flat and of finite presentation. -/
private theorem exists_idealSheafData_isFlatOver_strictTransformSheaf {T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {X : AlgebraicSpaces B S hS}
    {f : X ⟶ schemeSpace T} (hf : IsLocallyOfFinitePresentation B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (hFft : F.IsFiniteTypeOnSite)
    (U : OpenSubspaces B S hS (schemeSpace T).1) (hU : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (hFfp : ((modulePullback B S hS (restrictOverι f U)).obj F).IsFinitePresentationOnSite)
    (hFflat : IsFlatOver B S hS (restrictOver f U).2 (restrictOverHom f U).hom
      ((modulePullback B S hS (restrictOverι f U)).obj F)) {V : SmallEtale B S hS X.1}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V.obj.left)] {p : V.obj.left ⟶ T}
    (hp : V.obj.hom ≫ f.hom = yoneda.map p ≫ 𝟙 (yoneda.obj T)) :
    ∃ I : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData,
      FinitePresentation I.subschemeι ∧
        Disjoint (α := Set ((BigFppfOver.toScheme B S hS).obj T))
        (chartOpenOfOpenSubspace B S hS U.1 U.2 (selfChart B S hS T) :
          Set (etaleChartScheme B S hS (selfChart B S hS T)))
          (I.support : Set ((BigFppfOver.toScheme B S hS).obj T)) ∧
        (DCAG.StrictTransform.sheaf ((BigFppfOver.toScheme B S hS).map p)
          (AlgebraicGeometry.blowUpToBase I) (exceptionalIdeal I)
            (chartModule B S hS X.2 F V)).IsFinitePresentation ∧
          AlgebraicGeometry.IsFlatOver (pullback.snd ((BigFppfOver.toScheme B S hS).map p)
              (AlgebraicGeometry.blowUpToBase I)).toLRSHom.toShHom
            (DCAG.StrictTransform.sheaf ((BigFppfOver.toScheme B S hS).map p)
              (AlgebraicGeometry.blowUpToBase I) (exceptionalIdeal I)
                (chartModule B S hS X.2 F V)) := by
  let d : ChartDiagram B S hS X.1 (schemeSpace T).1 f.hom := ⟨V, selfChart B S hS T, p, hp⟩
  have hT := isAffineSpace_yoneda B S hS T ‹_›
  have hUι : IsQuasiCompact B S hS U.1.ι :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS (schemeSpace T).2
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hT) hU U.1.ι
  have hUc := (congrArg IsCompact (Set.inter_univ _)).mp
    (isRetrocompact_chartOpenOfOpenSubspace B S hS U.1 U.2 hUι (selfChart B S hS T)
      (isCompact_univ (X := (BigFppfOver.toScheme B S hS).obj T)) isOpen_univ)
  have : (chartModule B S hS X.2 F V).IsQuasicoherent :=
    isQuasicoherentOnCharts_of_isQuasicoherentOnSite B S hS _ _ hF V
  have : (chartModule B S hS X.2 F V).IsFiniteType :=
    isFiniteTypeOnCharts_of_isFiniteTypeOnSite B S hS X F hF hFft V
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) :=
    locallyOfFinitePresentation_chartDiagram B S hS hf d
  obtain ⟨I, hI, hUI, -, hfp, hflat⟩ :=
    exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_affineCharts
      ((BigFppfOver.toScheme B S hS).map p) (chartModule B S hS X.2 F V) _ hUc
      (isFinitePresentation_pullback_ι_chartModule f U d F hF hFfp)
      (isFlatOver_pullback_ι_chartModule f U d F hF hFflat)
  exact ⟨I, hI, hUI, hfp, hflat⟩

/-- Let `T` be an affine scheme, `f : X ⟶ T` locally of finite presentation with `X` quasi-compact,
`F` a quasi-coherent module of finite type on `X` and `U` a quasi-compact open subspace of `T` over
which `F` is flat and of finite presentation.  There is a flattening blowup of `T`. -/
theorem exists_isFlatteningBlowup_of_isAffine {T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {X : AlgebraicSpaces B S hS}
    (f : X ⟶ schemeSpace T) (hX : IsQuasiCompactSpace B S hS X.1)
    (hf : IsLocallyOfFinitePresentation B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (hFft : F.IsFiniteTypeOnSite)
    (U : OpenSubspaces B S hS (schemeSpace T).1) (hU : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (hFfp : ((modulePullback B S hS (restrictOverι f U)).obj F).IsFinitePresentationOnSite)
    (hFflat : IsFlatOver B S hS (restrictOver f U).2 (restrictOverHom f U).hom
      ((modulePullback B S hS (restrictOverι f U)).obj F)) :
    ∃ (Z : ClosedSubspaces B S hS (schemeSpace T).1) (A' : AlgebraicSpaces B S hS)
      (b : A' ⟶ schemeSpace T), IsFlatteningBlowup f F U Z b := by
  obtain ⟨V₀, v, hv, hvs⟩ := exists_affine_isSurjective_etaleChart B S hS _ X.2 hX
  let V : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk v, hv⟩
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.obj.left) := V₀.2
  obtain ⟨p, hp⟩ := yoneda.map_surjective (v ≫ f.hom)
  have hp' : V.obj.hom ≫ f.hom = yoneda.map p ≫ 𝟙 (yoneda.obj T) :=
    hp.symm.trans (Category.comp_id _).symm
  obtain ⟨I, hI, hUI, hfp, hflat⟩ :=
    exists_idealSheafData_isFlatOver_strictTransformSheaf hf F hF hFft U hU hFfp hFflat hp'
  exact ⟨closedSubspaceOfIdeal T I, _, schemeSpaceMap (blowUpObjHom T I),
    isFinitePresentation_closedSubspaceOfIdeal T I hI,
    disjoint_subspacePointSet_closedSubspaceOfIdeal U hUI,
    isBlowupAlong_schemeSpaceMap_blowUpObjHom T I,
    isFinitePresentationOnSite_and_isFlatOver_strictTransformSheaf I hp' F hF hvs hfp hflat⟩

end AlgebraicGeometry.Space
