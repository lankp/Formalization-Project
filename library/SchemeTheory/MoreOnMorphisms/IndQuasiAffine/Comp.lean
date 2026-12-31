/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/IndQuasiAffine/Comp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.Characterization

/-!
# Compositions of ind-quasi-affine morphisms

## Main results

* `AlgebraicGeometry.isIndQuasiAffineHom_comp`,
  `AlgebraicGeometry.isIndQuasiAffineHom_isStableUnderComposition`: a composition of
  ind-quasi-affine morphisms is ind-quasi-affine.
* `AlgebraicGeometry.isIndQuasiAffineHom_of_comp`: if `f ≫ g` is ind-quasi-affine, then so is `f`.

## References

* [Stacks Project, Tag 0F1V](https://stacks.math.columbia.edu/tag/0F1V)
* [Stacks Project, Tag 0F1X](https://stacks.math.columbia.edu/tag/0F1X)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f` be ind-quasi-affine, and let `W` be a compact open of the target that is quasi-affine.
Then a quasi-compact open of the source that lies over `W` is quasi-affine. -/
private lemma isQuasiAffine_of_le_preimage_of_isQuasiAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIndQuasiAffineHom f] {W : Y.Opens} [W.toScheme.IsQuasiAffine]
    (hW : IsCompact (W : Set Y)) {K : X.Opens} (hK : IsCompact (K : Set X))
    (hKW : K ≤ f ⁻¹ᵁ W) : K.toScheme.IsQuasiAffine := by
  let U : (f ⁻¹ᵁ W).toScheme.Opens := (f ⁻¹ᵁ W).ι ⁻¹ᵁ K
  let e : K.toScheme ≅ U.toScheme := (Scheme.Opens.isoOfLE hKW).symm
  have : CompactSpace K.toScheme := isCompact_iff_compactSpace.mp hK
  have hU : CompactSpace U.toScheme := (TopCat.homeoOfIso (asIso e.hom.base)).compactSpace
  have hW' : IsQuasiSeparated (W : Set Y) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ W.isOpen).mpr
      (inferInstance : QuasiSeparatedSpace W.toScheme)
  have hf := ((isIndQuasiAffineHom_tfae f).out 1 4).mp ‹IsIndQuasiAffineHom f›
  have : IsQuasiAffineHom (U.ι ≫ f ∣_ W) := hf W hW hW' U (isCompact_iff_compactSpace.mpr hU)
  have : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isQuasiAffineHom (U.ι ≫ f ∣_ W)
  exact Scheme.IsQuasiAffine.of_isAffineHom e.hom

/-- The composition of two ind-quasi-affine morphisms is ind-quasi-affine. -/
instance isIndQuasiAffineHom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIndQuasiAffineHom f] [IsIndQuasiAffineHom g] : IsIndQuasiAffineHom (f ≫ g) := by
  refine ⟨fun V hV ↦ ?_⟩
  rw [Scheme.Hom.comp_preimage]
  have hV' : IsIndQuasiAffine (g ⁻¹ᵁ V).toScheme :=
    IsIndQuasiAffineHom.isIndQuasiAffine_preimage V hV
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨W₀, hUW₀, hW₀⟩ := exists_opens_superset_isCompact
    (hU.image (f ∣_ (g ⁻¹ᵁ V)).continuous)
  have : W₀.toScheme.IsQuasiAffine := hV'.isQuasiAffine W₀ hW₀
  have : ((g ⁻¹ᵁ V).ι ''ᵁ W₀).toScheme.IsQuasiAffine :=
    Scheme.IsQuasiAffine.of_isAffineHom ((g ⁻¹ᵁ V).ι.isoImage W₀).inv
  have hle : (f ⁻¹ᵁ (g ⁻¹ᵁ V)).ι ''ᵁ U ≤ f ⁻¹ᵁ ((g ⁻¹ᵁ V).ι ''ᵁ W₀) := by
    rw [← image_morphismRestrict_preimage f (g ⁻¹ᵁ V) W₀]
    exact Scheme.Hom.image_mono _ fun x hx ↦ hUW₀ (Set.mem_image_of_mem _ hx)
  have := isQuasiAffine_of_le_preimage_of_isQuasiAffine f
    (hW₀.image (g ⁻¹ᵁ V).ι.continuous) (hU.image (f ⁻¹ᵁ (g ⁻¹ᵁ V)).ι.continuous) hle
  exact Scheme.IsQuasiAffine.of_isAffineHom ((f ⁻¹ᵁ (g ⁻¹ᵁ V)).ι.isoImage U).hom

/-- Ind-quasi-affine morphisms are stable under composition. -/
@[stacks 0F1V]
instance isIndQuasiAffineHom_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition
      (@IsIndQuasiAffineHom : MorphismProperty Scheme.{u}) where
  comp_mem f g _ _ := isIndQuasiAffineHom_comp f g

/-- If `f ≫ g` is ind-quasi-affine, then so is `f`. -/
@[stacks 0F1X]
theorem isIndQuasiAffineHom_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIndQuasiAffineHom (f ≫ g)] : IsIndQuasiAffineHom f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y)) isOpen_univ
  refine ⟨g ⁻¹ᵁ U, hyU, ?_⟩
  have : IsIndQuasiAffine ((f ≫ g) ⁻¹ᵁ U).toScheme :=
    IsIndQuasiAffineHom.isIndQuasiAffine_preimage U hU
  have : IsIndQuasiAffine (f ⁻¹ᵁ (g ⁻¹ᵁ U)).toScheme := by
    rwa [← Scheme.Hom.comp_preimage]
  exact isIndQuasiAffineHom_of_isIndQuasiAffine_source (f ∣_ (g ⁻¹ᵁ U))

end AlgebraicGeometry
