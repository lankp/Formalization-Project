/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/StableQuasiCompactOpen.lean and
StacksFrontier/AlgebraicGeometry/Descent/FlatChartDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# The saturation of an open subset of a chart

Let `g : h_V ⟶ G` be a morphism to a presheaf on the big fppf site of `S` that is open after
every base change.  The image of an open subset `T` of `V` in the space of points of `G` is open,
and its preimage in `V`, the saturation of `T`, is an open subscheme that is the base change of an
open subfunctor of `G`.

## Main results

* `AlgebraicGeometry.Space.presheafIsOpenMap_of_isPullback_of_flat`: a base change of a flat
  morphism locally of finite presentation is open.
* `AlgebraicGeometry.Space.image_pointsToScheme_preimage_image_pointsMap`: the saturation of `T` is
  `π₂ (π₁⁻¹ T)`, for the projections of `h_V ×[G] h_V`.
* `AlgebraicGeometry.Space.isCompact_preimage_image_pointsMap`: it is quasi-compact if `T` and `π₁`
  are.
* `AlgebraicGeometry.Space.exists_isPullback_ι_openSubspaceOfPoints_image`: the open subfunctor.

## References

* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS}

/-- Let `g : h_V ⟶ G` be the base change of a morphism `p : c ⟶ a` of the site, flat and locally of
finite presentation, along `G ⟶ h_a`.  Then every base change of `g` is an open map.  See also
[SGA 3, X 4.7]. -/
theorem presheafIsOpenMap_of_isPullback_of_flat
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a c : BigFppfOver B S hS}
    {π : G ⟶ yoneda.obj a} {p : c ⟶ a} {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ G}
    {ρ : yoneda.obj V ⟶ yoneda.obj c} (sq : IsPullback g ρ π (yoneda.map p))
    (hpf : Flat ((BigFppfOver.toScheme B S hS).map p))
    (hpp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p)) :
    (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g := by
  have _ := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.UniversallyOpen.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  have hg : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.UniversallyOpen.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g := MorphismProperty.of_isPullback sq.flip
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ p).2 (UniversallyOpen.of_flat _))
  exact MorphismProperty.relative_monotone (F := yoneda)
    (fun _ _ _ (_ : _root_.AlgebraicGeometry.UniversallyOpen _) ↦ Scheme.Hom.isOpenMap _) _ hg

/-- Let `g : h_V ⟶ G` be open after every base change.  The image of an open subset of `V` in the
space of points of `G` is open. -/
theorem isOpen_image_pointsMap_of_isOpen (g : yoneda.obj V ⟶ G)
    (hg : (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    {T : Set ((BigFppfOver.toScheme B S hS).obj V)} (hT : IsOpen T) :
    IsOpen (pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T)) :=
  isOpenMap_pointsMap_of_presheafIsOpenMap B S hS g hg _
    ((isOpen_pointTopology_yoneda_iff_isOpen_image B S hS V _).2
      (by rwa [Set.image_preimage_eq _ (surjective_pointsToScheme B S hS V)]))

/-- The saturation of a subset `T` of `V` for `g : h_V ⟶ G` is `π₂ (π₁⁻¹ T)`, where `π₁`, `π₂` are
the projections of the fibre product `h_D` of `g` with itself. -/
theorem image_pointsToScheme_preimage_image_pointsMap {D : BigFppfOver B S hS}
    (g : yoneda.obj V ⟶ G) {π₁ π₂ : D ⟶ V}
    (sq : IsPullback (yoneda.map π₁) (yoneda.map π₂) g g)
    (T : Set ((BigFppfOver.toScheme B S hS).obj V)) :
    pointsToScheme B S hS V ''
        (pointsMap B S hS (yoneda.obj V) g ⁻¹'
          (pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T))) =
      (BigFppfOver.toScheme B S hS).map π₂ ''
        ((BigFppfOver.toScheme B S hS).map π₁ ⁻¹' T) := by
  rw [preimage_image_pointsMap_of_isPullback B S hS sq, image_pointsToScheme_image_pointsMap]
  congr 1
  have hpre : pointsMap B S hS (yoneda.obj D) (yoneda.map π₁) ⁻¹'
      (pointsToScheme B S hS V ⁻¹' T) =
      pointsToScheme B S hS D ⁻¹' ((BigFppfOver.toScheme B S hS).map π₁ ⁻¹' T) := by
    ext w
    simp only [Set.mem_preimage, pointsToScheme_pointsMap_yoneda]
  rw [hpre, Set.image_preimage_eq _ (surjective_pointsToScheme B S hS D)]

/-- The saturation of an open subset of `V` is open. -/
theorem isOpen_preimage_image_pointsMap (g : yoneda.obj V ⟶ G)
    (hg : (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    {T : Set ((BigFppfOver.toScheme B S hS).obj V)} (hT : IsOpen T) :
    IsOpen (pointsToScheme B S hS V ''
      (pointsMap B S hS (yoneda.obj V) g ⁻¹'
        (pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T)))) :=
  (isOpen_pointTopology_yoneda_iff_isOpen_image B S hS V _).1
    ((isOpen_image_pointsMap_of_isOpen B S hS g hg hT).preimage
      (continuous_pointsMap B S hS g))

/-- The saturation of a quasi-compact open subset of `V` for `g : h_V ⟶ G` is quasi-compact if the
first projection of the fibre product of `g` with itself is. -/
theorem isCompact_preimage_image_pointsMap {D : BigFppfOver B S hS}
    (g : yoneda.obj V ⟶ G) {π₁ π₂ : D ⟶ V}
    (sq : IsPullback (yoneda.map π₁) (yoneda.map π₂) g g)
    (hπ₁ : QuasiCompact ((BigFppfOver.toScheme B S hS).map π₁))
    {T : Set ((BigFppfOver.toScheme B S hS).obj V)} (hTopen : IsOpen T) (hTcomp : IsCompact T) :
    IsCompact (pointsToScheme B S hS V ''
      (pointsMap B S hS (yoneda.obj V) g ⁻¹'
        (pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T)))) := by
  rw [image_pointsToScheme_preimage_image_pointsMap B S hS g sq]
  exact (hπ₁.isCompact_preimage T hTopen hTcomp).image
    ((BigFppfOver.toScheme B S hS).map π₂).continuous

/-- Let `g : h_V ⟶ G` be open after every base change and `T` an open subset of `V`.  The open
subscheme of `V` on the saturation of `T` is the base change along `g` of the open subfunctor of `G`
on the image of `T`. -/
theorem exists_isPullback_ι_openSubspaceOfPoints_image (g : yoneda.obj V ⟶ G)
    (hg : (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    {T : Set ((BigFppfOver.toScheme B S hS).obj V)} (hT : IsOpen T) :
    ∃ (b : BigFppfOver B S hS) (i : b ⟶ V)
      (k : yoneda.obj b ⟶ (openSubspaceOfPoints B S hS G
        (pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T))).toFunctor),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map i) =
          pointsToScheme B S hS V ''
            (pointsMap B S hS (yoneda.obj V) g ⁻¹'
              (pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T))) ∧
          IsPullback k (yoneda.map i)
            (openSubspaceOfPoints B S hS G
              (pointsMap B S hS (yoneda.obj V) g ''
                (pointsToScheme B S hS V ⁻¹' T))).ι g := by
  set W := pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T)
  set Vsat := pointsToScheme B S hS V '' (pointsMap B S hS (yoneda.obj V) g ⁻¹' W) with hVsat
  obtain ⟨b, i, hi, hirange, hiuniv⟩ := exists_restrict_bigFppfOver V
    ⟨Vsat, isOpen_preimage_image_pointsMap B S hS g hg hT⟩
  have hpoints : ∀ p : FieldValuedPoint B S hS (yoneda.obj V),
      pointsMap B S hS (yoneda.obj V) g (p.class B S hS (yoneda.obj V)) ∈ W ↔
        schemePoint B S hS V p ∈ Vsat := by
    intro p
    rw [hVsat, ← pointsToScheme_class B S hS V p,
      (injective_pointsToScheme B S hS V).mem_set_image]
    exact Iff.rfl
  have hkey : Subfunctor.range (yoneda.map i) =
      (openSubspaceOfPoints B S hS G W).preimage g :=
    range_yoneda_map_eq_preimage_openSubspaceOfPoints B S hS W g i Vsat hirange hiuniv hpoints
  have hsq := Subfunctor.isPullback_fromPreimage (openSubspaceOfPoints B S hS G W) g
  have hmono : Mono i := inverseImage_isOpenImmersion_le_monomorphisms i hi
  have hiso := Subfunctor.isIso_lift hkey.le hkey.ge
  refine ⟨b, i, Subfunctor.lift (yoneda.map i) hkey.le ≫
    (openSubspaceOfPoints B S hS G W).fromPreimage g, hi, hirange, ?_⟩
  refine IsPullback.of_iso_pullback
    ⟨by rw [Category.assoc, (openSubspaceOfPoints B S hS G W).fromPreimage_ι g,
      ← Category.assoc, Subfunctor.lift_ι]⟩
    (asIso (Subfunctor.lift (yoneda.map i) hkey.le) ≪≫ hsq.isoPullback) ?_ ?_
  · simp [hsq.isoPullback_hom_fst]
  · simp [hsq.isoPullback_hom_snd]

/-- If `g : h_V ⟶ G` is surjective on points, then the images of the members of a covering of `V`
cover the space of points of `G`. -/
theorem iUnion_image_pointsMap_eq_univ (g : yoneda.obj V ⟶ G)
    (hsurj : Function.Surjective (pointsMap B S hS (yoneda.obj V) g))
    {ι : Type*} (T : ι → Set ((BigFppfOver.toScheme B S hS).obj V))
    (hT : ⋃ i, T i = Set.univ) :
    ⋃ i, pointsMap B S hS (yoneda.obj V) g '' (pointsToScheme B S hS V ⁻¹' T i) =
      Set.univ := by
  rwa [← Set.image_iUnion, ← Set.preimage_iUnion, hT, Set.preimage_univ, Set.image_univ,
    Set.range_eq_univ]

end AlgebraicGeometry.Space
