/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactPointSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings

/-!
# Quasi-compactness of an algebraic space and of its space of points

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactSpace_iff_compactSpace_points`: an algebraic space over `S`
  is quasi-compact exactly when its space of points is.

## References

* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The space of points of the presheaf represented by a quasi-compact scheme is quasi-compact. -/
theorem compactSpace_points_yoneda (U : BigFppfOver B S hS)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)] :
    CompactSpace (points B S hS (yoneda.obj U)) :=
  (schemePointsHomeomorph B S hS U).symm.compactSpace

/-- The space of points of a quasi-compact algebraic space over `S` is quasi-compact. -/
theorem compactSpace_points_of_isQuasiCompactSpace
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (h : IsQuasiCompactSpace B S hS F) :
    CompactSpace (points B S hS F) := by
  obtain ⟨U, f, hcompact, hsurj, -⟩ := h
  exact @Function.Surjective.compactSpace _ _ _ _ _
    (continuous_pointsMap B S hS f) (@compactSpace_points_yoneda B S hS U hcompact)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).1 hsurj)

/-- Let `f` be an étale morphism from a scheme `U` to `F`, surjective on points, and let the space
of points of `F` be quasi-compact.  Finitely many members of the affine open cover of `U` have
images covering it. -/
theorem exists_finset_affineOpenCover_points_cover
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (h : CompactSpace (points B S hS F))
    {U : BigFppfOver B S hS} (f : yoneda.obj U ⟶ F)
    (hsurj : Function.Surjective (pointsMap B S hS (yoneda.obj U) f))
    (hetale : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    ∃ σ : Finset ((BigFppfOver.toScheme B S hS).obj U).affineOpenCover.I₀,
      ∀ y, ∃ i ∈ σ, ∃ w, pointsToScheme B S hS U w ∈
        Set.range ⇑(((BigFppfOver.toScheme B S hS).obj U).affineOpenCover.f i) ∧
        pointsMap B S hS (yoneda.obj U) f w = y := by
  let 𝒜 := ((BigFppfOver.toScheme B S hS).obj U).affineOpenCover
  let O : 𝒜.I₀ → Set (points B S hS F) := fun i ↦
    pointsMap B S hS (yoneda.obj U) f '' (pointsToScheme B S hS U ⁻¹' Set.range ⇑(𝒜.f i))
  have hOopen : ∀ i, IsOpen (O i) := fun i ↦ by
    refine isOpenMap_pointsMap_of_presheafEtale B S hS f hetale _
      ((isOpen_pointTopology_yoneda_iff_isOpen_image B S hS U _).mpr ?_)
    rw [Set.image_preimage_eq _ (surjective_pointsToScheme B S hS U)]
    exact (𝒜.f i).opensRange.2
  have hOcover : (Set.univ : Set (points B S hS F)) ⊆ ⋃ i, O i := fun y _ ↦ by
    obtain ⟨w, rfl⟩ := hsurj y
    exact Set.mem_iUnion.2 ⟨𝒜.idx (pointsToScheme B S hS U w), ⟨w, 𝒜.covers _, rfl⟩⟩
  obtain ⟨σ, hσ⟩ := (@isCompact_univ _ (pointTopology B S hS F) h).elim_finite_subcover
    O hOopen hOcover
  refine ⟨σ, fun y ↦ ?_⟩
  obtain ⟨i, hi, w, hw, hwq⟩ := Set.mem_iUnion₂.1 (hσ (Set.mem_univ y))
  exact ⟨i, hi, w, hw, hwq⟩

/-- An étale morphism of the site followed by an étale morphism from a scheme is étale. -/
theorem isEtale_yoneda_map_comp_of_presheafEtale {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {V U : BigFppfOver B S hS} (g : V ⟶ U)
    (hg : Etale ((BigFppfOver.toScheme B S hS).map g)) {f : yoneda.obj U ⟶ F}
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsEtale B S hS (yoneda.map g ≫ f) :=
  (isEtale_iff_presheaf_of_yoneda B S hS _).2 (etale_comp_of_scheme B S hS g f hg hf)

/-- For finitely many members of the affine open cover of a scheme `U` in the site, there is an
étale morphism `V ⟶ U` from a quasi-compact scheme in the site whose image contains them. -/
private theorem exists_compact_etale_of_finset (U : BigFppfOver B S hS)
    (σ : Finset ((BigFppfOver.toScheme B S hS).obj U).affineOpenCover.I₀) :
    ∃ (V : BigFppfOver B S hS) (g : V ⟶ U), CompactSpace ((BigFppfOver.toScheme B S hS).obj V) ∧
      Etale ((BigFppfOver.toScheme B S hS).map g) ∧
      ∀ i ∈ σ, Set.range (((BigFppfOver.toScheme B S hS).obj U).affineOpenCover.f i) ⊆
        Set.range ((BigFppfOver.toScheme B S hS).map g) := by
  let 𝒜 := ((BigFppfOver.toScheme B S hS).obj U).affineOpenCover
  let Y : {i // i ∈ σ} → Scheme.{u} := fun i ↦ Spec (𝒜.X i.1)
  let a : (∐ Y) ⟶ (BigFppfOver.toScheme B S hS).obj U := Sigma.desc fun i ↦ 𝒜.f i.1
  have hY : B.Contains (∐ Y) :=
    Scheme.size_sigmaObj_lt B.aleph0_lt_cutoff B.aleph0_lt_cutoff_cof Cardinal.mk_le_aleph0 Y
      fun i ↦ Scheme.size_lt_of_isOpenImmersion (𝒜.f i.1) U.left.property
  let a' : B.obj hY ⟶ U.left := B.inclusion.preimage a
  let g : (Over.mk (a' ≫ U.hom) : BigFppfOver B S hS) ⟶ U := Over.homMk a'
  have hg : (BigFppfOver.toScheme B S hS).map g = a := B.inclusion.map_preimage _
  have (i : {i // i ∈ σ}) : IsAffine (Y i) := isAffine_Spec _
  refine ⟨_, g, inferInstanceAs (CompactSpace (∐ Y : Scheme.{u})), hg ▸ Etale.sigmaDesc _, ?_⟩
  rintro i hi _ ⟨x, rfl⟩
  exact ⟨Sigma.ι Y ⟨i, hi⟩ x, by rw [hg, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

/-- An algebraic space over `S` with quasi-compact space of points is quasi-compact. -/
theorem isQuasiCompactSpace_of_compactSpace_points
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (h : CompactSpace (points B S hS F)) :
    IsQuasiCompactSpace B S hS F := by
  obtain ⟨U, f, hsurj, hetale⟩ := hF.exists_atlas
  obtain ⟨σ, hσ⟩ := exists_finset_affineOpenCover_points_cover B S hS h f
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).1 hsurj) hetale
  obtain ⟨V, g, hV, hg, hrange⟩ := exists_compact_etale_of_finset B S hS U σ
  refine ⟨V, yoneda.map g ≫ f, hV,
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF V _).2 fun y ↦ ?_,
    isEtale_yoneda_map_comp_of_presheafEtale B S hS g hg hetale⟩
  obtain ⟨i, hi, w, hw, rfl⟩ := hσ y
  obtain ⟨v, rfl⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS g w (hrange i hi hw)
  exact ⟨v, pointsMap_comp_apply B S hS _ f v⟩

/-- An algebraic space over `S` is quasi-compact exactly when its space of points is quasi-compact.
-/
@[stacks 03E4]
theorem isQuasiCompactSpace_iff_compactSpace_points
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    IsQuasiCompactSpace B S hS F ↔ CompactSpace (points B S hS F) :=
  ⟨compactSpace_points_of_isQuasiCompactSpace B S hS hF,
    isQuasiCompactSpace_of_compactSpace_points B S hS hF⟩

end AlgebraicGeometry.Space

end
