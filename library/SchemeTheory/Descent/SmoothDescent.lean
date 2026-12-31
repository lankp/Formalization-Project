/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SmoothDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.SmoothAlgebra

/-!
# Descent of smoothness along a surjective flat morphism

Let $X \to Y \to S$ be morphisms of schemes with $X \to Y$ surjective, flat and locally of finite
presentation. If $X \to S$ is smooth, then so is $Y \to S$.

## Main results

* `DCAG.Smooth.smooth_of_comp_of_fppf`: this statement.
* `DCAG.Smooth.smooth_of_comp_surjective_smooth`: the case of a surjective smooth morphism.

## References

* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 05B5](https://stacks.math.columbia.edu/tag/05B5)
* [Stacks Project, Tag 02K5](https://stacks.math.columbia.edu/tag/02K5)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Smooth

variable {X Y S : Scheme.{u}}

/-- For a surjective flat morphism `f : X ⟶ Y` locally of finite presentation with `Y` affine, there
is a smooth morphism `h : T ⟶ X` with `T` affine and `h ≫ f` surjective. -/
private theorem exists_affine_smooth_cover (f : X ⟶ Y) [IsAffine Y] [Surjective f] [Flat f]
    [LocallyOfFinitePresentation f] :
    ∃ (T : Scheme.{u}) (h : T ⟶ X), IsAffine T ∧ Smooth h ∧ Surjective (h ≫ f) := by
  obtain ⟨W : X.Opens, hW, hWsurj⟩ :=
    f.isOpenMap.exists_opens_image_eq_of_prespectralSpace f.continuous (by simp) isOpen_univ
      isCompact_univ
  have : CompactSpace (Scheme.Opens.toScheme W) := isCompact_iff_compactSpace.mp hW
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
  have : MorphismProperty.ContainsIdentities (@Smooth.{u}) :=
    HasRingHomProperty.containsIdentities
      RingHom.Smooth.holdsForLocalizationAway.containsIdentities
  obtain ⟨T, hT, hTsurj, hTsm, hTaff⟩ :=
    AlgebraicGeometry.Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource
      @Smooth.{u} (Scheme.Opens.toScheme W)
  have : Smooth hT := hTsm
  have : Surjective hT := hTsurj
  have hWf : Surjective (Scheme.Opens.ι W ≫ f) := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨x, hxW, hxy⟩ : y ∈ f.base '' W := by rw [hWsurj]; trivial
    exact ⟨⟨x, hxW⟩, hxy⟩
  refine ⟨T, hT ≫ Scheme.Opens.ι W, hTaff, inferInstance, ?_⟩
  simpa only [Category.assoc] using
    (show Surjective (hT ≫ (Scheme.Opens.ι W ≫ f)) from inferInstance)

/-- The case of `smooth_of_comp_of_fppf` where `Y` and `S` are affine. -/
private theorem smooth_of_comp_of_fppf_affine (f : X ⟶ Y) (q : Y ⟶ S) [IsAffine Y] [IsAffine S]
    [Surjective f] [Flat f] [LocallyOfFinitePresentation f] [Smooth (f ≫ q)] : Smooth q := by
  obtain ⟨T, h, hT, hh, hs⟩ := exists_affine_smooth_cover f
  have : IsAffine T := hT
  have : Smooth h := hh
  have : Surjective (h ≫ f) := hs
  have hsm : Smooth ((h ≫ f) ≫ q) := by
    rw [Category.assoc]
    infer_instance
  rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
  refine DCAG.RingTheory.SmoothDescent.ringHom_smooth_of_faithfullyFlat q.appTop.hom
    (h ≫ f).appTop.hom ?_
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (h ≫ f)).mp ⟨inferInstance, hs⟩)
    (HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) (h ≫ f) inferInstance)
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
    HasRingHomProperty.appTop (P := @Smooth) ((h ≫ f) ≫ q) hsm

/-- Let `f : X ⟶ Y` be surjective, flat and locally of finite presentation. If `f ≫ q` is smooth,
then so is `q`. -/
@[stacks 05B5 "smooth_permanence"]
theorem smooth_of_comp_of_fppf (f : X ⟶ Y) (q : Y ⟶ S) [Surjective f] [Flat f]
    [LocallyOfFinitePresentation f] [Smooth (f ≫ q)] : Smooth q := by
  refine ⟨?_⟩
  intro V hV U hU e
  let f' := f.resLE U (f ⁻¹ᵁ U) le_rfl
  let q' := q.resLE V U e
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : Surjective f' := surjective_resLE f U
  have : Flat f' := by dsimp only [f']; infer_instance
  have : LocallyOfFinitePresentation f' := by dsimp only [f']; infer_instance
  have : Smooth (f' ≫ q') := by
    change Smooth (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ q.resLE V U e)
    rw [Scheme.Hom.resLE_comp_resLE]
    infer_instance
  have hq' := smooth_of_comp_of_fppf_affine f' q'
  have hq'app := hq'.smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  dsimp only [q'] at hq'app
  rw [Scheme.Hom.resLE_appLE q e ⊤ ⊤ (by simp)] at hq'app
  exact (q.appLE_congr e (by simp) (by simp) (fun φ ↦ φ.hom.Smooth)).mpr hq'app

/-- Let `f : X ⟶ Y` be surjective and smooth. If `f ≫ q` is smooth, then so is `q`. -/
@[stacks 02KM "smooth_case", stacks 02K5]
theorem smooth_of_comp_surjective_smooth (f : X ⟶ Y) (q : Y ⟶ S) [Surjective f] [Smooth f]
    [Smooth (f ≫ q)] : Smooth q :=
  smooth_of_comp_of_fppf f q

end DCAG.Smooth
