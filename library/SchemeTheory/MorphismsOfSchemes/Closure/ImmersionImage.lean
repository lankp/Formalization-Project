/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Closure/ImmersionImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import Preliminaries.Tags.StacksAttribute

/-!
# The scheme-theoretic image of an immersion

Let `h : Z ⟶ X` be an immersion that is quasi-compact or has a reduced source.

## Main results

* `AlgebraicGeometry.isOpenImmersion_toImage`: `h` is an open immersion into its scheme-theoretic
  image.
* `AlgebraicGeometry.isSchemeTheoreticallyDense_toImage`: its image is scheme-theoretically dense
  there.
* `AlgebraicGeometry.isDominant_toImage`: its image is topologically dense there.

## References

* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism from a reduced scheme to its scheme-theoretic image is dominant. -/
private instance isDominant_toImage_of_isReduced {Z X : Scheme.{u}} (h : Z ⟶ X)
    [IsReduced Z] : IsDominant h.toImage := by
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range, h.imageι.isEmbedding.closure_eq_preimage_closure_image,
      ← Set.univ_subset_iff, ← Set.image_subset_iff, Set.image_univ,
      Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range h,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, ← Set.range_comp,
      ← TopCat.coe_comp, ← Scheme.Hom.comp_base, h.toImage_imageι]
  rfl

/-- A dominant immersion into a reduced scheme is an open immersion. -/
private lemma isOpenImmersion_of_dominant_reduced {Z X : Scheme.{u}} (f : Z ⟶ X)
    [IsImmersion f] [IsDominant f] [IsReduced X] : IsOpenImmersion f := by
  obtain ⟨W, a, b, ha, hb, hab⟩ :=
    (IsImmersion.isImmersion_iff_exists (f := f)).mp inferInstance
  let : IsClosedImmersion a := ha
  let : IsOpenImmersion b := hb
  have : IsDominant (a ≫ b) := by simpa [hab] using (inferInstance : IsDominant f)
  have : IsDominant a := IsDominant.of_comp_of_isOpenImmersion a b
  have : IsReduced W := AlgebraicGeometry.isReduced_of_isOpenImmersion b
  have : Surjective a :=
    surjective_of_isDominant_of_isClosed_range a a.isClosedEmbedding.isClosed_range
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  rw [← hab]
  infer_instance

/-- **Stacks 01RG.** An immersion that is quasi-compact or has a reduced source is an open immersion
into its scheme-theoretic image. -/
@[stacks 01RG "open immersion", ega "I 9.5.10" "Y open in closure"]
lemma isOpenImmersion_toImage {Z X : Scheme.{u}} (h : Z ⟶ X)
    [IsImmersion h] (hq_or_hr : QuasiCompact h ∨ IsReduced Z) :
    IsOpenImmersion h.toImage := by
  rcases hq_or_hr with _ | _
  · infer_instance
  · exact isOpenImmersion_of_dominant_reduced h.toImage

/-- **Stacks 01RG.** An immersion that is quasi-compact or has a reduced source has
scheme-theoretically dense image in its scheme-theoretic image. -/
@[stacks 01RG "scheme-theoretic density"]
lemma isSchemeTheoreticallyDense_toImage {Z X : Scheme.{u}} (h : Z ⟶ X)
    [IsImmersion h] (hq_or_hr : QuasiCompact h ∨ IsReduced Z) :
    (letI : IsOpenImmersion h.toImage := isOpenImmersion_toImage h hq_or_hr
     Scheme.Opens.IsSchemeTheoreticallyDense h.toImage.opensRange) := by
  let : IsOpenImmersion h.toImage := isOpenImmersion_toImage h hq_or_hr
  intro V
  rcases hq_or_hr with _ | _
  · let : IsSchemeTheoreticallyDominant h.toImage :=
      h.isSchemeTheoreticallyDominant_toImage
    let p := pullback.snd h.toImage V.ι
    have hp : IsSchemeTheoreticallyDominant p := by infer_instance
    have hp' : IsSchemeTheoreticallyDominant
        (p.isoOpensRange.hom ≫ p.opensRange.ι) := by simpa using hp
    have hker := (isSchemeTheoreticallyDominant_iff _).mp hp'
    rw [Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot_of_isIso,
      Scheme.IdealSheafData.map_bot] at hker
    have hdense : IsSchemeTheoreticallyDominant p.opensRange.ι :=
      (isSchemeTheoreticallyDominant_iff _).mpr hker
    have hrange : p.opensRange = V.ι ⁻¹ᵁ h.toImage.opensRange := by
      simpa [p] using Scheme.Hom.opensRange_pullbackSnd (f := h.toImage) (g := V.ι)
    rwa [← hrange]
  · have hU : Dense (h.toImage.opensRange : Set h.image) := by
      simpa only [Scheme.Hom.coe_opensRange] using
        (dense_iff_closure_eq.mpr (denseRange_iff_closure_range.mp h.toImage.denseRange))
    have : IsDominant ((V.ι ⁻¹ᵁ h.toImage.opensRange).ι) :=
      Opens.isDominant_ι (hU.preimage V.ι.isOpenEmbedding.isOpenMap)
    have : IsReduced V.toScheme := inferInstance
    exact IsSchemeTheoreticallyDominant.of_isDominant _

/-- **Stacks 01RG.** An immersion that is quasi-compact or has a reduced source has dense image in
its scheme-theoretic image. -/
@[stacks 01RG "topological density", ega "I 9.5.10" "topological density"]
lemma isDominant_toImage {Z X : Scheme.{u}} (h : Z ⟶ X)
    [IsImmersion h] (hq_or_hr : QuasiCompact h ∨ IsReduced Z) :
    IsDominant h.toImage := by
  rcases hq_or_hr with _ | _ <;> infer_instance

end AlgebraicGeometry

end
