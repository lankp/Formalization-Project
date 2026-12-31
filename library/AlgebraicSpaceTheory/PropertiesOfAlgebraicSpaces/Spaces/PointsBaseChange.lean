/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# Points and base change

For a cartesian square of presheaves on the big fppf site of `S`, surjectivity, openness and
closedness of the maps on points transfer along the base change.

## Main results

* `AlgebraicGeometry.Space.surjective_pointsMap_of_isPullback`: a base change of a morphism
  surjective on points is surjective on points.
* `AlgebraicGeometry.Space.preimage_image_pointsMap_of_isPullback`: the preimage of the image of a
  set of points is the image of its preimage.
* `AlgebraicGeometry.Space.isOpenMap_pointsMap_of_isPullback`: openness on points descends along a
  base change that detects open sets.
* `AlgebraicGeometry.Space.isClosedMap_pointsMap_of_presheafIsClosedMap`,
  `AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafIsOpenMap`: a morphism whose base changes
  along schemes are closed (open) maps is closed (open) on points.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The map on points, elementwise -/

/-- The map on points of a composite, at a point. -/
theorem pointsMap_comp_apply {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (α : F ⟶ G) (β : G ⟶ H)
    (w : points B S hS F) :
    pointsMap B S hS F (α ≫ β) w = pointsMap B S hS G β (pointsMap B S hS F α w) :=
  congrFun (pointsMap_comp B S hS F α β) w

/-- A commutative square of presheaves induces a commutative square of maps on points. -/
theorem pointsMap_apply_comm {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (hw : p ≫ f = q ≫ g) (w : points B S hS W) :
    pointsMap B S hS X f (pointsMap B S hS W p w) =
      pointsMap B S hS Z g (pointsMap B S hS W q w) := by
  rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, hw]

/-! ### Surjectivity -/

/-- A base change of a morphism of presheaves surjective on points is surjective on points. -/
theorem surjective_pointsMap_of_isPullback {W' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {c : W' ⟶ W} {p' : W' ⟶ Z'} {p : W ⟶ Z} {h : Z' ⟶ Z} (sq : IsPullback c p' p h)
    (hp : Function.Surjective (pointsMap B S hS W p)) :
    Function.Surjective (pointsMap B S hS W' p') := by
  intro z
  obtain ⟨w, hw⟩ := hp (pointsMap B S hS Z' h z)
  obtain ⟨u, -, hu⟩ := exists_points_of_isPullback B S hS sq w z hw
  exact ⟨u, hu⟩

/-! ### Openness along a base change -/

/-- For a cartesian square of presheaves, the preimage along the base morphism of the image of a set
of points is the image of its preimage. -/
theorem preimage_image_pointsMap_of_isPullback {W' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {c : W' ⟶ W} {p' : W' ⟶ Z'} {p : W ⟶ Z} {h : Z' ⟶ Z} (sq : IsPullback c p' p h)
    (C : Set (points B S hS W)) :
    pointsMap B S hS Z' h ⁻¹' (pointsMap B S hS W p '' C) =
      pointsMap B S hS W' p' '' (pointsMap B S hS W' c ⁻¹' C) := by
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hwC, hw⟩
    obtain ⟨v, hv₁, hv₂⟩ := exists_points_of_isPullback B S hS sq w z hw
    exact ⟨v, by rwa [Set.mem_preimage, hv₁], hv₂⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hv, pointsMap_apply_comm B S hS sq.w v⟩

/-- Openness on points descends along a base change whose base morphism detects open sets of points.
-/
theorem isOpenMap_pointsMap_of_isPullback {W' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {c : W' ⟶ W} {p' : W' ⟶ Z'} {p : W ⟶ Z} {h : Z' ⟶ Z} (sq : IsPullback c p' p h)
    (hdet : ∀ C : Set (points B S hS Z),
      @IsOpen _ (pointTopology B S hS Z') (pointsMap B S hS Z' h ⁻¹' C) →
        @IsOpen _ (pointTopology B S hS Z) C)
    (hp' : @IsOpenMap _ _ (pointTopology B S hS W') (pointTopology B S hS Z')
      (pointsMap B S hS W' p')) :
    @IsOpenMap _ _ (pointTopology B S hS W) (pointTopology B S hS Z)
      (pointsMap B S hS W p) := by
  intro C hC
  refine hdet _ ?_
  rw [preimage_image_pointsMap_of_isPullback B S hS sq]
  exact hp' _ (@IsOpen.preimage _ _ (pointTopology B S hS W') (pointTopology B S hS W) _
    (continuous_pointsMap B S hS c) _ hC)

/-! ### Base change along a composite -/

/-- The base change of `f` along `a ≫ g` is the base change along `a` of the base change of `f`
along `g`. -/
theorem exists_isPullback_pullback_fst_comp (f : X ⟶ Y) (g : Z ⟶ Y)
    {Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : Z' ⟶ Z) :
    ∃ m : pullback (a ≫ g) f ⟶ pullback g f,
      IsPullback m (pullback.fst (a ≫ g) f) (pullback.fst g f) a :=
  ⟨_, IsPullback.of_right' (IsPullback.of_hasPullback (a ≫ g) f).flip
    (IsPullback.of_hasPullback g f).flip⟩

/-- If `a : Z' ⟶ Z` detects open sets of points and $|Z' \times_Y X| \to |Z'|$ is open, then $|Z
\times_Y X| \to |Z|$ is open. -/
theorem isOpenMap_pointsMap_pullback_fst_of_comp (f : X ⟶ Y) (g : Z ⟶ Y)
    {Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : Z' ⟶ Z)
    (hdet : ∀ C : Set (points B S hS Z),
      @IsOpen _ (pointTopology B S hS Z') (pointsMap B S hS Z' a ⁻¹' C) →
        @IsOpen _ (pointTopology B S hS Z) C)
    (hp' : @IsOpenMap _ _ (pointTopology B S hS (pullback (a ≫ g) f))
      (pointTopology B S hS Z') (pointsMap B S hS _ (pullback.fst (a ≫ g) f))) :
    @IsOpenMap _ _ (pointTopology B S hS (pullback g f)) (pointTopology B S hS Z)
      (pointsMap B S hS _ (pullback.fst g f)) := by
  obtain ⟨m, sq⟩ := exists_isPullback_pullback_fst_comp B S hS f g a
  exact isOpenMap_pointsMap_of_isPullback B S hS sq hdet hp'

/-! ### Morphisms whose base changes along schemes are closed or open -/

/-- Having closed base changes along schemes is stable under base change. -/
private instance presheafIsClosedMapIsStableUnderBaseChange :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (topologically @IsClosedMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
  MorphismProperty.relative_isStableUnderBaseChange _

/-- Having open base changes along schemes is stable under base change. -/
private instance presheafIsOpenMapIsStableUnderBaseChange :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
  MorphismProperty.relative_isStableUnderBaseChange _

/-- A morphism of presheaves whose base changes along schemes are closed maps is closed on points.
-/
theorem isClosedMap_pointsMap_of_presheafIsClosedMap {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G)
    (hf : (MorphismProperty.inverseImage
      (topologically @IsClosedMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    @IsClosedMap _ _ (pointTopology B S hS F) (pointTopology B S hS G)
      (pointsMap B S hS F f) := by
  intro C hC
  rw [← @isOpen_compl_iff _ _ (pointTopology B S hS G), isOpen_pointTopology_iff]
  intro U b
  rw [Set.preimage_compl, ← isOpen_yoneda_iff_isSchemeOpen,
    @isOpen_compl_iff _ _ (pointTopology B S hS (yoneda.obj U)),
    preimage_image_pointsMap_of_isPullback B S hS (hf.rep.isPullback b)]
  exact (isClosedMap_pointsMap_yoneda_iff B S hS (hf.rep.snd b)).mpr (hf.property_snd b) _
    (@IsClosed.preimage _ _ (pointTopology B S hS (yoneda.obj (hf.rep.pullback b)))
      (pointTopology B S hS F) _ (continuous_pointsMap B S hS (hf.rep.fst b)) _ hC)

/-- A morphism of presheaves whose base changes along schemes are open maps is open on points. -/
theorem isOpenMap_pointsMap_of_presheafIsOpenMap {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G)
    (hf : (MorphismProperty.inverseImage
      (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    @IsOpenMap _ _ (pointTopology B S hS F) (pointTopology B S hS G)
      (pointsMap B S hS F f) := by
  intro C hC
  rw [isOpen_pointTopology_iff]
  intro U b
  rw [← isOpen_yoneda_iff_isSchemeOpen,
    preimage_image_pointsMap_of_isPullback B S hS (hf.rep.isPullback b)]
  exact (isOpenMap_pointsMap_yoneda_iff B S hS (hf.rep.snd b)).mpr (hf.property_snd b) _
    (@IsOpen.preimage _ _ (pointTopology B S hS (yoneda.obj (hf.rep.pullback b)))
      (pointTopology B S hS F) _ (continuous_pointsMap B S hS (hf.rep.fst b)) _ hC)

/-- If the base changes of `f : X ⟶ Y` along schemes are closed maps, then $|Z \times_Y X| \to |Z|$
is closed for every morphism of presheaves `g : Z ⟶ Y`. -/
theorem isClosedMap_pointsMap_pullback_fst_of_presheafIsClosedMap (f : X ⟶ Y)
    (hf : (MorphismProperty.inverseImage
      (topologically @IsClosedMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) (g : Z ⟶ Y) :
    @IsClosedMap _ _ (pointTopology B S hS (pullback g f)) (pointTopology B S hS Z)
      (pointsMap B S hS _ (pullback.fst g f)) :=
  isClosedMap_pointsMap_of_presheafIsClosedMap B S hS _
    (MorphismProperty.pullback_fst g f hf)

end AlgebraicGeometry.Space

end
