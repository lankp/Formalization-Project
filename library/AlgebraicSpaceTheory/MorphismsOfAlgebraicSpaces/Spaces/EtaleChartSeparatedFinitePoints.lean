/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartSeparatedFinitePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuasiSeparatedAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Finite sets of points and affine étale charts

Let `X` be an algebraic space separated over an affine scheme and `T ⟶ X` an étale chart with `T`
affine. The scheme `T ×_X T` is quasi-compact. The preimage in `T` of a finite set of points of `X`
is finite.

## References

* [Stacks Project, Tag 03HD](https://stacks.math.columbia.edu/tag/03HD)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03IJ](https://stacks.math.columbia.edu/tag/03IJ)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u

namespace DCAG.Spaces

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Let `T ⟶ X ⟶ Y` be morphisms. The fibre product `T ×_X T` is the base change of the diagonal `X
⟶ X ×_Y X` along `T ×_Y T ⟶ X ×_Y X`. -/
theorem isPullback_selfPullback_diagonal {X Y T : C} (f : X ⟶ Y) (φ : T ⟶ X) {t : T ⟶ Y}
    (ht : φ ≫ f = t) :
    IsPullback (pullback.fst φ φ ≫ φ)
      (pullback.lift (pullback.fst φ φ) (pullback.snd φ φ)
        (by rw [← ht, ← Category.assoc, ← Category.assoc, pullback.condition]) :
        pullback φ φ ⟶ pullback t t)
      (pullback.diagonal f)
      (pullback.lift (pullback.fst t t ≫ φ) (pullback.snd t t ≫ φ)
        (by rw [Category.assoc, Category.assoc, ht, pullback.condition])) := by
  subst ht
  simpa only [pullback.map, Category.comp_id] using pullback_map_diagonal_isPullback φ φ f

end DCAG.Spaces

namespace AlgebraicGeometry.Space

open DCAG.Spaces

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X` be separated over an affine scheme and `T ⟶ X` a morphism from an affine scheme. The
fibre product `T ×_X T` is a quasi-compact scheme. -/
theorem exists_compactSpace_selfPullback_of_isSeparated_to_affine
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y₀ T : BigFppfOver B S hS}
    (hY₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    {f : X ⟶ yoneda.obj Y₀} (hf : IsSeparated B S hS f) (φ : yoneda.obj T ⟶ X) :
    ∃ (Q : BigFppfOver B S hS) (_ : pullback φ φ ≅ yoneda.obj Q),
      CompactSpace ((BigFppfOver.toScheme B S hS).obj Q) := by
  have _ := hY₀
  have _ := hT
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  obtain ⟨t, ht⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective (φ ≫ f)
  have sq1 := isPullback_selfPullback_diagonal f φ ht.symm
  set isoP := PreservesPullback.iso (yoneda (C := BigFppfOver B S hS)) t t
  have hgc : (pullback.fst (yoneda.map t) (yoneda.map t) ≫ φ) ≫ f =
      (pullback.snd (yoneda.map t) (yoneda.map t) ≫ φ) ≫ f := by
    rw [Category.assoc, Category.assoc, ← ht, pullback.condition]
  set g : yoneda.obj (pullback t t) ⟶ pullback f f :=
    isoP.hom ≫ pullback.lift (pullback.fst (yoneda.map t) (yoneda.map t) ≫ φ)
      (pullback.snd (yoneda.map t) (yoneda.map t) ≫ φ) hgc with hg
  have sq2 : IsPullback (pullback.fst φ φ ≫ φ)
      (pullback.lift (pullback.fst φ φ) (pullback.snd φ φ)
        (by rw [ht, ← Category.assoc, ← Category.assoc, pullback.condition]) ≫ isoP.inv)
      (pullback.diagonal f) g :=
    CategoryTheory.IsPullback.of_snd_comp_isIso (by simpa [hg] using sq1)
  have _ : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hf.rep.snd g)) := hf.property_snd g
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj (pullback t t)) :=
    IsAffine.of_isPullback ((IsPullback.of_hasPullback t t).map (BigFppfOver.toScheme B S hS))
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.rep.pullback g)) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (hf.rep.snd g))
  exact ⟨hf.rep.pullback g, sq2.isoIsPullback _ _ (hf.rep.isPullback g), inferInstance⟩

/-- A morphism from a quasi-compact scheme to an affine scheme is quasi-compact. -/
private theorem isQuasiCompact_of_iso_yoneda_of_compactSpace
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T Q : BigFppfOver B S hS}
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (hQ : CompactSpace ((BigFppfOver.toScheme B S hS).obj Q))
    (e : F ≅ yoneda.obj Q) (p : F ⟶ yoneda.obj T) :
    IsQuasiCompact B S hS p := by
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have _ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    MorphismProperty.inverseImage_isStableUnderBaseChange _ _
  obtain ⟨m, hm⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective (e.inv ≫ p)
  have hrel := (MorphismProperty.relative_map_iff
    (P := MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda)).2
    (quasiCompact_of_compactSpace_of_isAffine ((BigFppfOver.toScheme B S hS).map m) hT hQ)
  refine isQuasiCompact_of_presheaf_quasiCompact B S hS ?_
  rw [show p = e.hom ≫ yoneda.map m by rw [hm, Iso.hom_inv_id_assoc]]
  exact MorphismProperty.RespectsIso.precomp _ e.hom _ hrel

/-- Let `X` be separated over an affine scheme and `T ⟶ X` a morphism from an affine scheme. The
projections `T ×_X T ⟶ T` are quasi-compact. -/
theorem isQuasiCompact_selfPullback_of_isSeparated_to_affine
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y₀ T : BigFppfOver B S hS}
    (hY₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    {f : X ⟶ yoneda.obj Y₀} (hf : IsSeparated B S hS f) (φ : yoneda.obj T ⟶ X) :
    IsQuasiCompact B S hS (pullback.fst φ φ) ∧ IsQuasiCompact B S hS (pullback.snd φ φ) := by
  obtain ⟨Q, e, hQ⟩ :=
    exists_compactSpace_selfPullback_of_isSeparated_to_affine B S hS hY₀ hT hf φ
  constructor <;> exact isQuasiCompact_of_iso_yoneda_of_compactSpace B S hS hT hQ e _

/-- Let `X` be separated over an affine scheme and `T ⟶ X` an étale chart with `T` affine. The
preimage in `T` of a finite set of points of `X` is finite. -/
theorem finite_preimage_pointsMap_of_affine_etale_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y₀ T : BigFppfOver B S hS}
    (hY₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj Y₀))
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    {f : X ⟶ yoneda.obj Y₀} (hf : IsSeparated B S hS f)
    (φ : yoneda.obj T ⟶ X) (hφ : IsEtale B S hS φ)
    {s : Set (points B S hS X)} (hs : s.Finite) :
    (pointsMap B S hS (yoneda.obj T) φ ⁻¹' s).Finite := by
  obtain ⟨hqc1, hqc2⟩ :=
    isQuasiCompact_selfPullback_of_isSeparated_to_affine B S hS hY₀ hT hf φ
  exact hs.preimage' fun a _ ↦
    finite_fiber_pointsMap_of_etale_presentation B S hS X T φ hφ hqc1 hqc2 a

end AlgebraicGeometry.Space

end
