/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEffectiveDescent
public import SchemeTheory.Descent.SchemeProperty.Reduced
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants

/-!
# The reduced closed subspace on a closed set of points

Let `X` be an algebraic space over `S` and let `T` be a closed set of points of `X`.  There is a
unique reduced closed subspace of `X` with set of points `T`.

Let `U` be an étale chart of `X`.  The reduced closed subscheme of `U` on the preimage of `T` is
invariant under the relation `U ×_X U`, since étale morphisms pull back reduced closed subschemes to
reduced closed subschemes.  So it defines a closed subspace of `X`.

## Main definitions

* `AlgebraicGeometry.Space.atlasPointSet`, `AlgebraicGeometry.Space.atlasVanishingIdeal`,
  `AlgebraicGeometry.Space.atlasReducedSubscheme`: the preimage of `T` in a chart, its ideal and its
  reduced closed subscheme.
* `AlgebraicGeometry.Space.reducedClosedSubspaceOfChart`: the subspace given by a chart.
* `AlgebraicGeometry.Space.reducedClosedSubspace`: the subspace given by a chosen chart.

## Main results

* `AlgebraicGeometry.isReduced_of_smooth`: a scheme which is smooth over a reduced scheme is
  reduced.
* `AlgebraicGeometry.Space.isInvariantSubscheme_atlasReducedSubscheme`: the reduced closed subscheme
  of a chart is invariant.
* `AlgebraicGeometry.Space.existsUnique_reducedClosedSubspace`: existence and uniqueness.

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 033B](https://stacks.math.columbia.edu/tag/033B)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 07TW](https://stacks.math.columbia.edu/tag/07TW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Reduced schemes and smooth morphisms -/

/-- A scheme which is smooth over a reduced scheme is reduced. -/
theorem isReduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsReduced Y] :
    IsReduced X := by
  let 𝒰 := Y.affineOpenCover.openCover
  have (i : (𝒰.pullback₁ f).I₀) : IsReduced ((𝒰.pullback₁ f).X i) := by
    have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    have : Smooth (pullback.snd f (𝒰.f i)) :=
      MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback f (𝒰.f i)) ‹_›
    have : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
    have : IsReduced (𝒰.X i) := isReduced_of_isOpenImmersion (𝒰.f i)
    have : IsReduced (pullback f (𝒰.f i)) :=
      isReduced_of_smooth_of_isAffine (pullback.snd f (𝒰.f i))
    exact this
  exact IsReduced.of_openCover X (𝒰.pullback₁ f)

/-- A scheme which is étale over a reduced scheme is reduced. -/
theorem isReduced_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsReduced Y] :
    IsReduced X :=
  isReduced_of_smooth f

/-! ### Reduced closed subschemes and étale morphisms -/

namespace Scheme.IdealSheafData

/-- The preimage of a reduced closed subscheme under an étale morphism is reduced. -/
theorem isReduced_subscheme_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    [Etale f] (hI : IsReduced I.subscheme) :
    IsReduced (I.comap f).subscheme := by
  have : IsReduced I.subscheme := hI
  have : IsReduced (pullback f I.subschemeι) :=
    isReduced_of_etale (pullback.snd f I.subschemeι)
  exact ObjectProperty.prop_of_iso (P := fun Z : Scheme.{u} ↦ IsReduced Z)
    (I.comapIso f).symm ‹_›

/-- Two reduced closed subschemes with the same support are equal. -/
theorem eq_of_isReduced_subscheme_of_support_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (hI : IsReduced I.subscheme) (hJ : IsReduced J.subscheme) (h : I.support = J.support) :
    I = J := by
  have : IsReduced I.subscheme := hI
  have : IsReduced J.subscheme := hJ
  rw [eq_vanishingIdeal_of_isReduced_subscheme I I.support rfl,
    eq_vanishingIdeal_of_isReduced_subscheme J I.support h.symm]

/-- Two étale morphisms pull back a reduced closed subscheme to the same subobject if the preimages
have the same support. -/
theorem pullback_subobject_eq_of_support_comap_eq {U R : Scheme.{u}} (I : U.IdealSheafData)
    (f g : R ⟶ U) [Etale f] [Etale g] (hI : IsReduced I.subscheme)
    (hfg : (I.comap f).support = (I.comap g).support) :
    (Subobject.pullback f).obj (Subobject.mk I.subschemeι) =
      (Subobject.pullback g).obj (Subobject.mk I.subschemeι) := by
  have hideal : I.comap f = I.comap g :=
    eq_of_isReduced_subscheme_of_support_eq _ _ (isReduced_subscheme_comap I f hI)
      (isReduced_subscheme_comap I g hI) hfg
  have key : ∀ (h : R ⟶ U), (Subobject.pullback h).obj (Subobject.mk I.subschemeι) =
      Subobject.mk (I.comap h).subschemeι := by
    intro h
    have hh : (I.comapIso h).hom ≫ (pullbackSymmetry h I.subschemeι).hom ≫
        pullback.snd I.subschemeι h = (I.comap h).subschemeι := by
      rw [pullbackSymmetry_hom_comp_snd]
      exact comapIso_hom_fst I h
    rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback I.subschemeι h)]
    refine Subobject.mk_eq_mk_of_comm _ _
      (I.comapIso h ≪≫ pullbackSymmetry h I.subschemeι).symm ?_
    rw [← hh]
    simp
  rw [key f, key g, hideal]

end Scheme.IdealSheafData

/-! ### The reduced closed subscheme of a chart -/

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}

/-- The maps `pointsToScheme` and `pointsEquivScheme` are inverse to each other. -/
theorem pointsToScheme_pointsEquivScheme_symm (V : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj V) :
    pointsToScheme B S hS V ((pointsEquivScheme B S hS V).symm x) = x :=
  (pointsEquivScheme B S hS V).apply_symm_apply x

/-- The set of points of the chart `U` over a set `T` of points of `X`. -/
noncomputable def atlasPointSet (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X)) :
    Set ((BigFppfOver.toScheme B S hS).obj U) :=
  {x | pointsMap B S hS (yoneda.obj U) φ ((pointsEquivScheme B S hS U).symm x) ∈ T}

/-- A point of `U` lies in `atlasPointSet` exactly when its image in `X` lies in `T`. -/
theorem mem_atlasPointSet_iff (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X))
    (x : (BigFppfOver.toScheme B S hS).obj U) :
    x ∈ atlasPointSet B S hS φ T ↔
      pointsMap B S hS (yoneda.obj U) φ ((pointsEquivScheme B S hS U).symm x) ∈ T :=
  Iff.rfl

/-- The set `atlasPointSet` is the image of the preimage of `T`. -/
theorem atlasPointSet_eq_image (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X)) :
    atlasPointSet B S hS φ T =
      pointsToScheme B S hS U '' (pointsMap B S hS (yoneda.obj U) φ ⁻¹' T) :=
  (Equiv.image_eq_preimage_symm (pointsEquivScheme B S hS U)
    (pointsMap B S hS (yoneda.obj U) φ ⁻¹' T)).symm

/-- The set of points of a chart over a closed set is closed. -/
theorem isClosed_atlasPointSet (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X))
    (hT : IsClosed T) : IsClosed (atlasPointSet B S hS φ T) := by
  rw [atlasPointSet_eq_image, ← isClosed_pointTopology_yoneda_iff_isClosed_image]
  exact hT.preimage (continuous_pointsMap B S hS φ)

/-- The bijection `pointsEquivScheme` is natural. -/
theorem pointsEquivScheme_symm_map {V : BigFppfOver B S hS} (h : V ⟶ U)
    (x : (BigFppfOver.toScheme B S hS).obj V) :
    (pointsEquivScheme B S hS U).symm (((BigFppfOver.toScheme B S hS).map h).base x) =
      pointsMap B S hS (yoneda.obj V) (yoneda.map h)
        ((pointsEquivScheme B S hS V).symm x) :=
  (pointsEquivScheme B S hS U).symm_apply_eq.2 <| by
    change _ = pointsToScheme B S hS U (pointsMap B S hS (yoneda.obj V) (yoneda.map h)
      ((pointsEquivScheme B S hS V).symm x))
    rw [pointsToScheme_pointsMap_yoneda, pointsToScheme_pointsEquivScheme_symm]

/-- The image of a point under `h : V ⟶ U` lies over `T` exactly when the point of `X` it defines
lies in `T`. -/
theorem mem_atlasPointSet_map_iff {V : BigFppfOver B S hS} (h : V ⟶ U)
    (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X))
    (x : (BigFppfOver.toScheme B S hS).obj V) :
    ((BigFppfOver.toScheme B S hS).map h).base x ∈ atlasPointSet B S hS φ T ↔
      pointsMap B S hS (yoneda.obj V) (yoneda.map h ≫ φ)
        ((pointsEquivScheme B S hS V).symm x) ∈ T := by
  rw [mem_atlasPointSet_iff, pointsEquivScheme_symm_map, pointsMap_comp]
  exact Iff.rfl

variable {φ : yoneda.obj U ⟶ X}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)

include hs in
/-- The two projections of the relation of a chart form a pullback square over the chart. -/
theorem isPullback_yoneda_map_atlasRelation :
    IsPullback (yoneda.map (atlasRelationTarget B S hS hs))
      (yoneda.map (atlasRelationSource B S hS hs)) φ φ := by
  rw [show yoneda.map (atlasRelationTarget B S hS hs) = hs.rep.fst φ from
    yoneda.map_preimage _]
  exact hs.rep.isPullback φ

include hs he in
/-- The source projection of the relation of an étale chart is étale. -/
theorem etale_atlasRelationSource :
    _root_.AlgebraicGeometry.Etale
      ((BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hs)) :=
  he.property φ _ _ (isPullback_yoneda_map_atlasRelation B S hS hs)

include hs he in
/-- The target projection of the relation of an étale chart is étale. -/
theorem etale_atlasRelationTarget :
    _root_.AlgebraicGeometry.Etale
      ((BigFppfOver.toScheme B S hS).map (atlasRelationTarget B S hS hs)) :=
  he.property φ _ _ (isPullback_yoneda_map_atlasRelation B S hS hs).flip

/-- The ideal of the reduced closed subscheme of `U` on the points over a closed set `T`. -/
noncomputable def atlasVanishingIdeal (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X))
    (hT : IsClosed T) : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨atlasPointSet B S hS φ T, isClosed_atlasPointSet B S hS φ T hT⟩

/-- The support of `atlasVanishingIdeal` is the set of points over `T`. -/
theorem coe_support_atlasVanishingIdeal (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X))
    (hT : IsClosed T) :
    ((atlasVanishingIdeal B S hS φ T hT).support :
      Set ((BigFppfOver.toScheme B S hS).obj U)) = atlasPointSet B S hS φ T :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- The reduced closed subscheme of `U` on the points over a closed set `T`, as a subobject. -/
noncomputable def atlasReducedSubscheme (φ : yoneda.obj U ⟶ X) (T : Set (points B S hS X))
    (hT : IsClosed T) : Subobject ((BigFppfOver.toScheme B S hS).obj U) :=
  Subobject.mk (atlasVanishingIdeal B S hS φ T hT).subschemeι

/-- The subobject `atlasReducedSubscheme` is a closed subscheme. -/
theorem isClosedImmersion_arrow_atlasReducedSubscheme (φ : yoneda.obj U ⟶ X)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      (atlasReducedSubscheme B S hS φ T hT).arrow := by
  change _root_.AlgebraicGeometry.IsClosedImmersion
    (Subobject.mk (atlasVanishingIdeal B S hS φ T hT).subschemeι).arrow
  rw [← Subobject.underlyingIso_hom_comp_eq_mk
    (atlasVanishingIdeal B S hS φ T hT).subschemeι]
  infer_instance

/-- The subobject `atlasReducedSubscheme` is an immersed subscheme. -/
theorem isImmersion_arrow_atlasReducedSubscheme (φ : yoneda.obj U ⟶ X)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    _root_.AlgebraicGeometry.IsImmersion (atlasReducedSubscheme B S hS φ T hT).arrow :=
  have := isClosedImmersion_arrow_atlasReducedSubscheme B S hS φ T hT
  inferInstance

/-- The scheme `atlasReducedSubscheme` is reduced. -/
theorem isReduced_atlasReducedSubscheme (φ : yoneda.obj U ⟶ X)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsReduced (Subobject.underlying.obj (atlasReducedSubscheme B S hS φ T hT)) :=
  ObjectProperty.prop_of_iso (P := fun Z : Scheme.{u} ↦ IsReduced Z)
    (Subobject.underlyingIso (atlasVanishingIdeal B S hS φ T hT).subschemeι).symm
    (Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _)

include hs he in
/-- The reduced closed subscheme of a chart is invariant under the relation of the chart. -/
theorem isInvariantSubscheme_atlasReducedSubscheme (T : Set (points B S hS X))
    (hT : IsClosed T) :
    IsInvariantSubscheme B S hS hs (atlasReducedSubscheme B S hS φ T hT) := by
  have ht := etale_atlasRelationTarget B S hS hs he
  have hsrc := etale_atlasRelationSource B S hS hs he
  have hsupp : ((atlasVanishingIdeal B S hS φ T hT).comap
        ((BigFppfOver.toScheme B S hS).map (atlasRelationTarget B S hS hs))).support =
      ((atlasVanishingIdeal B S hS φ T hT).comap
        ((BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hs))).support := by
    refine Closeds.ext ?_
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    change ((BigFppfOver.toScheme B S hS).map (atlasRelationTarget B S hS hs)).base ⁻¹'
        ((atlasVanishingIdeal B S hS φ T hT).support : Set _) =
      ((BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hs)).base ⁻¹'
        ((atlasVanishingIdeal B S hS φ T hT).support : Set _)
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, coe_support_atlasVanishingIdeal,
      mem_atlasPointSet_map_iff, mem_atlasPointSet_map_iff,
      yoneda_map_atlasRelationSource_comp B S hS hs]
  exact Scheme.IdealSheafData.pullback_subobject_eq_of_support_comap_eq
    (atlasVanishingIdeal B S hS φ T hT) _ _
    (Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _) hsupp

/-! ### The subspace given by a chart -/

/-- The map on points induced by a morphism of the site is the map of schemes, under the bijection
`pointsEquivScheme`. -/
theorem pointsMap_yoneda_map_eq {V : BigFppfOver B S hS} (h : V ⟶ U) :
    pointsMap B S hS (yoneda.obj V) (yoneda.map h) =
      (pointsEquivScheme B S hS U).symm ∘ ((BigFppfOver.toScheme B S hS).map h).base ∘
        (pointsEquivScheme B S hS V) := by
  funext w
  refine (pointsEquivScheme B S hS U).injective ?_
  rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
  exact pointsToScheme_pointsMap_yoneda B S hS h w

/-- The range on points of a morphism of the site is the range of the map of schemes. -/
theorem range_pointsMap_yoneda_map {V : BigFppfOver B S hS} (h : V ⟶ U) :
    Set.range (pointsMap B S hS (yoneda.obj V) (yoneda.map h)) =
      (pointsEquivScheme B S hS U).symm ''
        Set.range ((BigFppfOver.toScheme B S hS).map h).base := by
  rw [pointsMap_yoneda_map_eq, Set.range_comp, Set.range_comp,
    (pointsEquivScheme B S hS V).surjective.range_eq, Set.image_univ]

/-- The set of points of a chart over a subspace `W` is the range of the base change of `W` to the
chart. -/
theorem range_map_eq_atlasPointSet (W : Subfunctor X) {V : BigFppfOver B S hS}
    {i : V ⟶ U} {k : yoneda.obj V ⟶ W.toFunctor}
    (hk : IsPullback k (yoneda.map i) W.ι φ) :
    Set.range ((BigFppfOver.toScheme B S hS).map i).base =
      atlasPointSet B S hS φ (Set.range (pointsMap B S hS W.toFunctor W.ι)) := by
  ext x
  rw [mem_atlasPointSet_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨pointsMap B S hS (yoneda.obj V) k ((pointsEquivScheme B S hS V).symm v), ?_⟩
    rw [pointsEquivScheme_symm_map, ← Function.comp_apply
        (f := pointsMap B S hS (yoneda.obj U) φ), ← pointsMap_comp, ← hk.w, pointsMap_comp,
      Function.comp_apply]
  · rintro ⟨z, hz⟩
    obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS hk z
      ((pointsEquivScheme B S hS U).symm x) hz
    refine ⟨(pointsEquivScheme B S hS V) w, (pointsEquivScheme B S hS U).symm.injective ?_⟩
    rwa [pointsEquivScheme_symm_map, Equiv.symm_apply_apply]

/-- The subspace of `X` given by the reduced closed subscheme of a chart `φ` on the points over `T`.
-/
noncomputable def reducedClosedSubspaceOfChart (φ : yoneda.obj U ⟶ X)
    (T : Set (points B S hS X)) (hT : IsClosed T) : Subfunctor X :=
  invariantSubspace B S hS φ (atlasReducedSubscheme B S hS φ T hT)

/-- The property of morphisms of presheaves given by a property of morphisms of schemes is stable
under base change if the latter is. -/
private theorem presheaf_inverseImage_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {F₁ F₂ F₃ F₄ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F₁ ⟶ F₃} {g : F₂ ⟶ F₃} {f' : F₄ ⟶ F₂} {g' : F₄ ⟶ F₁} (h : IsPullback f' g' g f)
    (hg : (MorphismProperty.presheaf (MorphismProperty.inverseImage P
      (BigFppfOver.toScheme B S hS))) g) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage P
      (BigFppfOver.toScheme B S hS))) g' :=
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS))
  MorphismProperty.of_isPullback h hg

/-- Composition with an isomorphism does not change the range of a morphism of schemes. -/
private theorem range_iso_comp {A A' Y : Scheme.{u}} (ε : A ≅ A') (g : A' ⟶ Y) :
    Set.range (ε.hom ≫ g).base = Set.range g.base := by
  simp [Set.range_comp]

include hs he in
/-- The subspace given by a chart has a surjective étale chart `V` with `V` reduced, whose range in
`U` is the set of points over `T`. -/
theorem exists_reducedChart (T : Set (points B S hS X)) (hT : IsClosed T) :
    ∃ (V : BigFppfOver B S hS) (i : V ⟶ U)
      (k : yoneda.obj V ⟶ (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) k ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) k ∧
        IsReduced ((BigFppfOver.toScheme B S hS).obj V) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map i).base =
          atlasPointSet B S hS φ T ∧
        k ≫ (reducedClosedSubspaceOfChart B S hS φ T hT).ι = yoneda.map i ≫ φ := by
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS _
    (isImmersion_arrow_atlasReducedSubscheme B S hS φ T hT)
  obtain ⟨k, hk⟩ := exists_isPullback_yoneda_presentation B S hS hs _
    (isInvariantSubscheme_atlasReducedSubscheme B S hS hs he T hT) i e hei
  refine ⟨V, i, k, presheaf_inverseImage_of_isPullback B S hS _ hk.flip hs,
    presheaf_inverseImage_of_isPullback B S hS _ hk.flip he,
    ObjectProperty.prop_of_iso (P := fun Z : Scheme.{u} ↦ IsReduced Z) e.symm
      (isReduced_atlasReducedSubscheme B S hS φ T hT), ?_, hk.w⟩
  have h2 : Set.range ⇑(atlasVanishingIdeal B S hS φ T hT).subschemeι =
      Set.range ⇑(atlasReducedSubscheme B S hS φ T hT).arrow := by
    rw [show (atlasVanishingIdeal B S hS φ T hT).subschemeι =
        (Subobject.underlyingIso (atlasVanishingIdeal B S hS φ T hT).subschemeι).symm.hom ≫
          (atlasReducedSubscheme B S hS φ T hT).arrow from
      (Subobject.underlyingIso_arrow _).symm]
    exact range_iso_comp _ _
  rw [← hei, range_iso_comp e _, ← h2, Scheme.IdealSheafData.range_subschemeι]
  exact coe_support_atlasVanishingIdeal B S hS φ T hT

include hs he in
/-- The subspace given by a chart is reduced. -/
theorem hasEtaleLocalProperty_isReduced_reducedClosedSubspaceOfChart
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    HasEtaleLocalProperty B S hS (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor
      (fun Y : Scheme.{u} ↦ IsReduced Y) := by
  obtain ⟨V, i, k, hks, hke, hVred, -, -⟩ := exists_reducedChart B S hS hs he T hT
  exact ⟨V, k, hks, hke, hVred⟩

include hs he in
/-- The set of points of the subspace given by a chart is `T`. -/
theorem range_pointsMap_ι_reducedClosedSubspaceOfChart (T : Set (points B S hS X))
    (hT : IsClosed T) :
    Set.range (pointsMap B S hS (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor
      (reducedClosedSubspaceOfChart B S hS φ T hT).ι) = T := by
  obtain ⟨V, i, k, hks, -, -, hi, hw⟩ := exists_reducedChart B S hS hs he T hT
  have hcomp : Set.range (pointsMap B S hS
        (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor
        (reducedClosedSubspaceOfChart B S hS φ T hT).ι) =
      Set.range (pointsMap B S hS (yoneda.obj V) (k ≫
        (reducedClosedSubspaceOfChart B S hS φ T hT).ι)) := by
    rw [pointsMap_comp]
    exact ((isSurjective_of_presheafSurjective B S hS k hks).range_comp _).symm
  rw [hcomp, hw, pointsMap_comp, Set.range_comp, range_pointsMap_yoneda_map, hi]
  change pointsMap B S hS (yoneda.obj U) φ ''
    ((pointsEquivScheme B S hS U).symm '' atlasPointSet B S hS φ T) = T
  rw [show atlasPointSet B S hS φ T =
      (pointsEquivScheme B S hS U).symm ⁻¹' (pointsMap B S hS (yoneda.obj U) φ ⁻¹' T) from rfl,
    Set.image_preimage_eq _ (pointsEquivScheme B S hS U).symm.surjective,
    Set.image_preimage_eq _ (isSurjective_of_presheafSurjective B S hS φ hs)]

include hs he in
/-- The subspace given by a chart is a closed subspace. -/
theorem isClosedSubspace_reducedClosedSubspaceOfChart
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsClosedSubspace B S hS (reducedClosedSubspaceOfChart B S hS φ T hT) := by
  have him := isImmersion_arrow_atlasReducedSubscheme B S hS φ T hT
  have hci := isClosedImmersion_arrow_atlasReducedSubscheme B S hS φ T hT
  have hinv := isInvariantSubscheme_atlasReducedSubscheme B S hS hs he T hT
  have hA := isAlgebraicSpace_and_presheaf_invariantSubspace B S hS hs he
    (isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS) hX _ him hci hinv
  have hloc := DCAG.Descent.isClosedImmersion_isLocalAtTarget_fpqc
  exact ⟨hA.1, presheaf_invariantSubspace_of_isLocalAtTarget B S hS hs he _ him hci hinv
    hA.2.rep⟩

/-! ### Uniqueness -/

/-- A scheme with an étale morphism to a reduced algebraic space is reduced. -/
theorem isReduced_of_hasEtaleLocalProperty_isReduced
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : HasEtaleLocalProperty B S hS F (fun Y : Scheme.{u} ↦ IsReduced Y))
    {V : BigFppfOver B S hS} {ψ : yoneda.obj V ⟶ F}
    (hψe : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) ψ) :
    IsReduced ((BigFppfOver.toScheme B S hS).obj V) := by
  obtain ⟨V₀, χ, hχs, hχe, hV₀⟩ := hF
  have hc₁s : Surjective ((BigFppfOver.toScheme B S hS).map (hχs.rep.snd ψ)) :=
    hχs.property_snd ψ
  have hc₁e : _root_.AlgebraicGeometry.Etale
      ((BigFppfOver.toScheme B S hS).map (hχs.rep.snd ψ)) := hχe.property_snd ψ
  have hsq : IsPullback (yoneda.map (hχs.rep.snd ψ))
      (yoneda.map (yoneda.preimage (hχs.rep.fst ψ))) ψ χ := by
    rw [yoneda.map_preimage]
    exact (hχs.rep.isPullback ψ).flip
  have hc₀e : _root_.AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (hχs.rep.fst ψ))) := hψe.property χ _ _ hsq
  have hV₀' : IsReduced ((BigFppfOver.toScheme B S hS).obj V₀) := hV₀
  have : IsReduced ((BigFppfOver.toScheme B S hS).obj (hχs.rep.pullback ψ)) :=
    isReduced_of_etale ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (hχs.rep.fst ψ)))
  exact isReduced_of_flat_of_surjective ((BigFppfOver.toScheme B S hS).map (hχs.rep.snd ψ))

include hs in
/-- An invariant subscheme of a chart which defines a closed subspace of `X` is a closed subscheme.
-/
theorem isClosedImmersion_arrow_of_isClosedSubspace_invariantSubspace
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (himZ : _root_.AlgebraicGeometry.IsImmersion Z.arrow)
    (hinvZ : IsInvariantSubscheme B S hS hs Z)
    (hc : IsClosedSubspace B S hS (invariantSubspace B S hS φ Z)) :
    _root_.AlgebraicGeometry.IsClosedImmersion Z.arrow := by
  have hRI : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hci : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ)) := hc.2.property_snd φ
  have hmono : Mono ((BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ)) := inferInstance
  have hpres : (Subobject.underlyingIso
        ((BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ))).symm.hom ≫
      (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ))).arrow =
      (BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ) := Subobject.underlyingIso_arrow _
  have hsp : subschemePoints B S hS
      (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ))) =
      subschemePoints B S hS Z := by
    rw [subschemePoints_eq_range B S hS _ _ hpres,
      range_yoneda_snd_eq_preimage B S hS φ hc.2.rep,
      preimage_invariantSubspace B S hS hs Z hinvZ]
  have hZeq : Subobject.mk ((BigFppfOver.toScheme B S hS).map (hc.2.rep.snd φ)) = Z :=
    subschemePoints_injective B S hS
      ((property_toScheme_map_iff_of_presentation B S hS _ _ hpres
        (@_root_.AlgebraicGeometry.IsImmersion.{u})).1 inferInstance) himZ hsp
  rw [← hZeq]
  exact (property_toScheme_map_iff_of_presentation B S hS _ _ hpres
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})).1 hci

/-- A reduced closed subscheme of a chart whose support is the set of points over `T` is
`atlasReducedSubscheme`. -/
theorem eq_atlasReducedSubscheme (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hciZ : _root_.AlgebraicGeometry.IsClosedImmersion Z.arrow)
    (hredZ : IsReduced (Subobject.underlying.obj Z))
    (T : Set (points B S hS X)) (hT : IsClosed T)
    (hrange : Set.range Z.arrow.base = atlasPointSet B S hS φ T) :
    Z = atlasReducedSubscheme B S hS φ T hT := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
      (atlasVanishingIdeal B S hS φ T hT) Z.arrow).2
        (by rw [coe_support_atlasVanishingIdeal B S hS φ T hT, hrange])
    rw [← Subobject.mk_arrow Z]
    exact Subobject.mk_le_mk_of_comm g hg
  · have hker : Scheme.Hom.ker Z.arrow ≤ atlasVanishingIdeal B S hS φ T hT := by
      refine le_trans (Scheme.IdealSheafData.le_radical _) (le_of_eq ?_)
      rw [← Scheme.IdealSheafData.vanishingIdeal_support]
      refine congrArg Scheme.IdealSheafData.vanishingIdeal (Closeds.ext ?_)
      rw [Scheme.Hom.support_ker Z.arrow, hrange]
      exact (isClosed_atlasPointSet B S hS φ T hT).closure_eq
    rw [← Subobject.mk_arrow Z]
    exact Subobject.mk_le_mk_of_comm
      (IsClosedImmersion.lift Z.arrow _
        (by rwa [Scheme.IdealSheafData.ker_subschemeι]))
      (IsClosedImmersion.lift_fac _ _ _)

include hs he in
/-- A reduced closed subspace of `X` with set of points `T` is the subspace given by any surjective
étale chart. -/
theorem eq_reducedClosedSubspaceOfChart (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) (W : Subfunctor X)
    (hWc : IsClosedSubspace B S hS W)
    (hWT : Set.range (pointsMap B S hS W.toFunctor W.ι) = T)
    (hWr : HasEtaleLocalProperty B S hS W.toFunctor (fun Y : Scheme.{u} ↦ IsReduced Y)) :
    W = reducedClosedSubspaceOfChart B S hS φ T hT := by
  have hWi : IsLocallyClosedSubspace B S hS W :=
    ⟨hWc.1, MorphismProperty.relative_monotone
      (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS)
        isClosedImmersion_le_isImmersion) _ hWc.2⟩
  obtain ⟨ZW, ⟨himW, hinvW⟩, hZW⟩ := exists_invariantSubspace_eq B S hS hs he hX W hWi
  subst hZW
  have hciW := isClosedImmersion_arrow_of_isClosedSubspace_invariantSubspace
    B S hS hs ZW himW hinvW hWc
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS ZW himW
  obtain ⟨k, hk⟩ := exists_isPullback_yoneda_presentation B S hS hs ZW hinvW i e hei
  have hredV : IsReduced ((BigFppfOver.toScheme B S hS).obj V) :=
    isReduced_of_hasEtaleLocalProperty_isReduced B S hS hWr
      (presheaf_inverseImage_of_isPullback B S hS _ hk.flip he)
  have hredZW : IsReduced (Subobject.underlying.obj ZW) :=
    ObjectProperty.prop_of_iso (P := fun Z : Scheme.{u} ↦ IsReduced Z) e hredV
  have hrange : Set.range ZW.arrow.base = atlasPointSet B S hS φ T := by
    have h1 := range_map_eq_atlasPointSet B S hS (invariantSubspace B S hS φ ZW) hk
    rwa [hWT, ← hei, range_iso_comp] at h1
  rw [reducedClosedSubspaceOfChart,
    ← eq_atlasReducedSubscheme B S hS ZW hciW hredZW T hT hrange]

/-! ### The reduced closed subspace of an algebraic space -/

/-- The reduced closed subspace of an algebraic space with a given closed set of points, defined by
a chosen étale chart. -/
@[stacks 03IQ "the subspace itself, on a closed set of points"]
noncomputable def reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) : Subfunctor X :=
  reducedClosedSubspaceOfChart B S hS
    (Classical.choose (Classical.choose_spec hX.exists_atlas)) T hT

/-- The set of points of the reduced closed subspace on `T` is `T`. -/
@[stacks 03IQ "property (a): the point set of the subspace is the given closed set"]
theorem range_pointsMap_ι_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    Set.range (pointsMap B S hS (reducedClosedSubspace B S hS X hX T hT).toFunctor
      (reducedClosedSubspace B S hS X hX T hT).ι) = T :=
  range_pointsMap_ι_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 T hT

/-- The reduced closed subspace is reduced. -/
@[stacks 03IQ "property (b): the subspace is reduced"]
theorem hasEtaleLocalProperty_isReduced_reducedClosedSubspace
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    HasEtaleLocalProperty B S hS (reducedClosedSubspace B S hS X hX T hT).toFunctor
      (fun Y : Scheme.{u} ↦ IsReduced Y) :=
  hasEtaleLocalProperty_isReduced_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 T hT

/-- The reduced closed subspace is a closed subspace. -/
@[stacks 03IQ "property (c): the subspace is a closed subspace"]
theorem isClosedSubspace_reducedClosedSubspace
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsClosedSubspace B S hS (reducedClosedSubspace B S hS X hX T hT) :=
  isClosedSubspace_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 hX T hT

/-- A reduced closed subspace with set of points `T` is `reducedClosedSubspace`. -/
@[stacks 03IQ "uniqueness"]
theorem eq_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) (W : Subfunctor X)
    (hWc : IsClosedSubspace B S hS W)
    (hWT : Set.range (pointsMap B S hS W.toFunctor W.ι) = T)
    (hWr : HasEtaleLocalProperty B S hS W.toFunctor (fun Y : Scheme.{u} ↦ IsReduced Y)) :
    W = reducedClosedSubspace B S hS X hX T hT :=
  eq_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2
    hX T hT W hWc hWT hWr

/-- For every closed set `T` of points of an algebraic space there is a unique reduced closed
subspace with set of points `T`. -/
@[stacks 03IQ "existence and uniqueness", stacks 03IP]
theorem existsUnique_reducedClosedSubspace
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    ∃! Z : Subfunctor X,
      IsClosedSubspace B S hS Z ∧
        Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T ∧
          HasEtaleLocalProperty B S hS Z.toFunctor (fun Y : Scheme.{u} ↦ IsReduced Y) :=
  ⟨reducedClosedSubspace B S hS X hX T hT,
    ⟨isClosedSubspace_reducedClosedSubspace B S hS X hX T hT,
      range_pointsMap_ι_reducedClosedSubspace B S hS X hX T hT,
      hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X hX T hT⟩,
    fun W hW ↦ eq_reducedClosedSubspace B S hS X hX T hT W hW.1 hW.2.1 hW.2.2⟩

end Space

end AlgebraicGeometry

end
