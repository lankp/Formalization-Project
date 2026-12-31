/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ProjBaseChangeGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.ProjPoly
public import SchemeTheory.Divisors.ProjChartSquare

/-!
# `Proj` commutes with base change

Let `A` be a graded `R`-algebra with grading `𝒜 : ℕ → Submodule R A`, let `S` be an `R`-algebra and
let `ψ : A → S ⊗[R] A` be the canonical map. The squares of `Proj (S ⊗[R] A)` over `Proj A`, with
the spectra of the parts of degree zero and with `Spec S ⟶ Spec R`, are cartesian ([Stacks, Tag 01N2
(2)]).

## Main results

* `AlgebraicGeometry.Proj.isPullback_awayι_map`: For `s : A` homogeneous of positive degree, the
  square formed by `Spec (Away ℬ (f s)) ⟶ Spec (Away 𝒜 s)`, the two chart immersions and `Proj.map
  f` is cartesian.
* `AlgebraicGeometry.Proj.isIso_map`: A graded ring homomorphism with a two-sided graded inverse
  induces an isomorphism of projective spectra.
* `AlgebraicGeometry.Proj.opensRange_eq_preimage_of_isPullback`: In a cartesian square whose bottom
  edge `iV` is an open immersion, the image of the left edge `iU` is the inverse image of the image
  of `iV`.
* `DCAG.ProjBaseChange.isPullback_map_toSpecZero`: `Proj (S ⊗[R] A)` is the fibre product of `Proj
  A` and the spectrum of the part of degree zero of the base-changed grading over `Spec (𝒜 0)`.
* `DCAG.ProjBaseChange.isPullback_map_Spec`: For a graded `R`-algebra `A` and an `R`-algebra `S`,
  the square formed by `Proj (S ⊗[R] A) ⟶ Proj A` and the structure morphisms to `Spec S` and `Spec
  R` is cartesian.
* `DCAG.ProjBaseChange.projZeroRingHom'_comp_algebraMap` and
  `DCAG.ProjBaseChange.isPullback_map_Spec_projZeroRingHom`: the same square with the structure
  morphism of `Proj A` written through the degree-zero projection `A → 𝒜 0`.
* `DCAG.ProjBaseChange.isOpenImmersion_map` and `DCAG.ProjBaseChange.opensRange_map`: if `Spec S ⟶
  Spec R` is an open immersion then so is `Proj (S ⊗[R] A) ⟶ Proj A`, with image the preimage of the
  image of `Spec S`.
* `DCAG.ProjBaseChange.isPullback_map_of_baseChange`,
  `DCAG.ProjBaseChange.isOpenImmersion_map_of_baseChange` and
  `DCAG.ProjBaseChange.opensRange_map_of_baseChange`: the same three statements for a graded ring
  `ℬ` isomorphic to the base change.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousIdeal
open HomogeneousLocalization Graded CommRingCat

universe u

namespace AlgebraicGeometry.Proj

/-! ### The chart of `Proj ℬ` over a chart of `Proj 𝒜` -/

section Chart

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- For `s : A` homogeneous of positive degree, the square formed by
`Spec (Away ℬ (f s)) ⟶ Spec (Away 𝒜 s)`, the two chart immersions and `Proj.map f` is cartesian. -/
theorem isPullback_awayι_map (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f) {i : ℕ} (hi : 0 < i) (s : A)
    (hs : s ∈ 𝒜 i) :
    IsPullback (Spec.map (ofHom (Away.map f s))) (awayι ℬ (f s) (map_mem f hs) hi)
      (awayι 𝒜 s hs hi) (Proj.map f hf) :=
  IsOpenImmersion.isPullback _ _ _ _ (awayι_comp_map f hf hi s hs) <| by
    rw [opensRange_awayι, opensRange_awayι]
    exact map_preimage_basicOpen f hf s

end Chart

/-! ### `Proj` of an isomorphism of graded rings -/

section IsIso

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A graded ring homomorphism with a two-sided graded inverse induces an isomorphism of projective
spectra. -/
theorem isIso_map {f : 𝒜 →+*ᵍ ℬ} (hf : ℬ₊ ≤ 𝒜₊.map f) {g : ℬ →+*ᵍ 𝒜} (hg : 𝒜₊ ≤ ℬ₊.map g)
    (hfg : g.comp f = GradedRingHom.id 𝒜) (hgf : f.comp g = GradedRingHom.id ℬ) :
    IsIso (Proj.map f hf) :=
  ⟨Proj.map g hg, map_comp_map_eq_id hg hf hgf, map_comp_map_eq_id hf hg hfg⟩

end IsIso

/-! ### Ranges in a cartesian square along an open immersion -/

section OpensRange

/-- In a cartesian square whose bottom edge `iV` is an open immersion, the image of the left edge
`iU` is the inverse image of the image of `iV`. -/
theorem opensRange_eq_preimage_of_isPullback {X Y U V : Scheme.{u}} {g : X ⟶ Y} {f' : U ⟶ V}
    {iU : U ⟶ X} {iV : V ⟶ Y} [IsOpenImmersion iV] [IsOpenImmersion iU]
    (H : IsPullback f' iU iV g) : iU.opensRange = g ⁻¹ᵁ iV.opensRange := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H ⊤
  rwa [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange] at h

end OpensRange

end AlgebraicGeometry.Proj

namespace DCAG.ProjBaseChange

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-! ### The base-change square over the degree-zero parts -/

/-- The base change of a chart of `Proj A` is its pullback along `DCAG.ProjBaseChange.map`. -/
theorem isPullback_awayι_map {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (hd : 0 < d) :
    IsPullback (Spec.map (ofHom (awayMap 𝒜 S a)))
      (Proj.awayι (grading 𝒜 S) ((1 : S) ⊗ₜ[R] a) (tmul_one_mem 𝒜 S ha) hd)
      (Proj.awayι 𝒜 a ha hd) (map 𝒜 S) :=
  Proj.isPullback_awayι_map (includeRight 𝒜 S) (irrelevant_le_map 𝒜 S) hd a ha

/-- The square of `DCAG.ProjBaseChange.isPullback_map_toSpecZero` over a chart of `Proj A`: the
pullback of `DCAG.ProjBaseChange.map` along the chart immersion is cartesian over the map of rings
of degree zero. -/
theorem isPullback_pullbackSnd_awayι {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (hd : 0 < d) :
    IsPullback (pullback.snd (map 𝒜 S) (Proj.awayι 𝒜 a ha hd))
      (pullback.fst (map 𝒜 S) (Proj.awayι 𝒜 a ha hd) ≫ Proj.toSpecZero (grading 𝒜 S))
      (Proj.awayι 𝒜 a ha hd ≫ Proj.toSpecZero 𝒜)
      (Spec.map (ofHom (includeRight 𝒜 S).gradedZeroRingHom)) := by
  have hC := (isPullback_awayι_map 𝒜 S ha hd).flip
  refine (isPullback_Spec_awayMap_toZero 𝒜 S ha).of_iso hC.isoPullback (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    exact hC.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← Category.assoc, hC.isoPullback_hom_fst, Proj.awayι_toSpecZero]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [Proj.awayι_toSpecZero]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- `Proj (S ⊗[R] A)` is the fibre product of `Proj A` and the spectrum of the part of degree zero
of the base-changed grading over `Spec (𝒜 0)`. -/
theorem isPullback_map_toSpecZero :
    IsPullback (map 𝒜 S) (Proj.toSpecZero (grading 𝒜 S)) (Proj.toSpecZero 𝒜)
      (Spec.map (ofHom (includeRight 𝒜 S).gradedZeroRingHom)) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover 𝒜).openCover fun j ↦ ?_
  obtain ⟨i, a⟩ := j
  exact isPullback_pullbackSnd_awayι 𝒜 S a.2 i.2

/-! ### The base-change square over the base rings -/

/-- For a graded `R`-algebra `A` and an `R`-algebra `S`, the square formed by `Proj (S ⊗[R] A) ⟶
Proj A` and the structure morphisms to `Spec S` and `Spec R` is cartesian. See also [EGA, II 2.8.9].
-/
@[ega "II 2.8.10" "fibre product square"]
theorem isPullback_map_Spec :
    IsPullback (map 𝒜 S)
      (Proj.toSpecZero (grading 𝒜 S) ≫ Spec.map (ofHom (algebraMap S ↥(grading 𝒜 S 0))))
      (Proj.toSpecZero 𝒜 ≫ Spec.map (ofHom (algebraMap R ↥(𝒜 0))))
      (Spec.map (ofHom (algebraMap R S))) :=
  (isPullback_map_toSpecZero 𝒜 S).paste_vert (isPullback_Spec_gradedZeroRingHom 𝒜 S)

/-- The structure map `R → 𝒜 0` of the part of degree zero of a graded `R`-algebra is the structure
map `R → A` followed by the projection to degree zero. -/
theorem projZeroRingHom'_comp_algebraMap :
    (GradedRing.projZeroRingHom' 𝒜).comp (algebraMap R A) = algebraMap R ↥(𝒜 0) :=
  RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply,
      show algebraMap R A r = ((algebraMap R ↥(𝒜 0) r : ↥(𝒜 0)) : A) from rfl,
      GradedRing.projZeroRingHom'_apply_coe]

/-! ### The open-immersion case -/

section OpenImmersion

variable [IsOpenImmersion (Spec.map (ofHom (algebraMap R S)))]

/-- If `Spec S ⟶ Spec R` is an open immersion, then so is `Proj (S ⊗[R] A) ⟶ Proj A`. -/
instance isOpenImmersion_map : IsOpenImmersion (map 𝒜 S) :=
  MorphismProperty.of_isPullback (isPullback_map_Spec 𝒜 S).flip inferInstance

end OpenImmersion

/-! ### The form `DCAG.RelativeProj.Data` asks for -/

section Transport

variable {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ}
  [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ} (hf : ℬ₊ ≤ 𝒜₊.map f) {e : grading 𝒜 S →+*ᵍ ℬ}
  (he : ℬ₊ ≤ (grading 𝒜 S)₊.map e) {e' : ℬ →+*ᵍ grading 𝒜 S}
  (he' : (grading 𝒜 S)₊ ≤ ℬ₊.map e')
  (hee' : e'.comp e = GradedRingHom.id (grading 𝒜 S)) (he'e : e.comp e' = GradedRingHom.id ℬ)
  (hfe : f = e.comp (includeRight 𝒜 S))

include hfe in
/-- A graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` that factors as the base change `𝒜 → S ⊗[R] 𝒜`
followed by a graded isomorphism `S ⊗[R] 𝒜 ≅ ℬ` induces on projective spectra the base-change
morphism of `DCAG.ProjBaseChange.map` preceded by an isomorphism. -/
theorem map_eq_comp_of_baseChange : Proj.map f hf = Proj.map e he ≫ map 𝒜 S := by
  refine (Proj.map_congr hfe hf
    (irrelevant_le_map_comp (irrelevant_le_map 𝒜 S) he)).trans ?_
  exact Proj.map_comp (includeRight 𝒜 S) e (irrelevant_le_map 𝒜 S) he

include he he' hee' he'e hfe in
/-- Let `ℬ` be isomorphic, as a graded ring, to the base change `S ⊗[R] 𝒜`, compatibly with `f`. The
square formed by `Proj ℬ ⟶ Proj 𝒜` and the structure morphisms to `Spec S` and `Spec R` is cartesian
([Stacks, Tag 01N2 (2)]). -/
theorem isPullback_map_of_baseChange :
    IsPullback (Proj.map f hf)
      (Proj.map e he ≫ Proj.toSpecZero (grading 𝒜 S) ≫
        Spec.map (ofHom (algebraMap S ↥(grading 𝒜 S 0))))
      (Proj.toSpecZero 𝒜 ≫ Spec.map (ofHom (algebraMap R ↥(𝒜 0))))
      (Spec.map (ofHom (algebraMap R S))) := by
  have hiso := Proj.isIso_map he he' hee' he'e
  have hcomp := map_eq_comp_of_baseChange 𝒜 S hf he hfe
  refine (isPullback_map_Spec 𝒜 S).of_iso (asIso (Proj.map e he)).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [hcomp]
  · simp
  · simp
  · simp

variable [IsOpenImmersion (Spec.map (ofHom (algebraMap R S)))]

include he he' hee' he'e hfe in
/-- If `ℬ` is a graded ring isomorphic to the base change `S ⊗[R] 𝒜`, compatibly with `f`, and `Spec
S ⟶ Spec R` is an open immersion, then `Proj ℬ ⟶ Proj 𝒜` is an open immersion. -/
theorem isOpenImmersion_map_of_baseChange : IsOpenImmersion (Proj.map f hf) :=
  MorphismProperty.of_isPullback
    (isPullback_map_of_baseChange 𝒜 S hf he he' hee' he'e hfe).flip inferInstance

end Transport

end DCAG.ProjBaseChange
