/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/ProjAway.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.AwayLocalization
public import SchemeTheory.Divisors.RelativeProj

/-!
# `Proj` of a degreewise localization

Let `φ : 𝒜 → ℬ` be a graded ring map that is the localization at an element `g` of degree
zero in every degree.  Then `Proj ℬ ⟶ Proj 𝒜` is an open immersion onto `D₊(g)`.

## Main results

* `DCAG.ProjAway.isOpenImmersion_map`: the open immersion.
* `DCAG.ProjAway.opensRange_map`: its image.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization HomogeneousIdeal Graded
open DCAG.GradedLocalization

universe u

namespace DCAG.ProjAway

variable {A B : Type u} {σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {φ : 𝒜 →+*ᵍ ℬ} {g b : A} {d : ℕ}

/-- The morphism `Spec ℬ_{(φ b)} ⟶ Spec 𝒜_{(b)}` is an open immersion. -/
theorem isOpenImmersion_specMap_awayMap (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hb : b ∈ 𝒜 d) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Away.map φ b))) := by
  let := (Away.map φ b).toAlgebra
  have := h.isLocalization_awayMap hg hb
  exact IsOpenImmersion.of_isLocalization (chartElem hg hb)

/-- The image of `Spec ℬ_{(φ b)} ⟶ Spec 𝒜_{(b)}` is the basic open of `g / 1`. -/
theorem range_specMap_awayMap (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hb : b ∈ 𝒜 d) :
    Set.range (Spec.map (CommRingCat.ofHom (Away.map φ b))).base =
      (PrimeSpectrum.basicOpen (chartElem hg hb) : Set (PrimeSpectrum (Away 𝒜 b))) := by
  let := (Away.map φ b).toAlgebra
  have := h.isLocalization_awayMap hg hb
  exact PrimeSpectrum.localization_away_comap_range _ _

/-- The fraction `g / 1` is the image of `g` under `𝒜 0 → 𝒜_{(b)}`. -/
theorem chartElem_eq_fromZeroRingHom (hg : g ∈ 𝒜 0) (hb : b ∈ 𝒜 d) :
    chartElem hg hb = fromZeroRingHom 𝒜 (Submonoid.powers b) ⟨g, hg⟩ :=
  HomogeneousLocalization.val_injective _ (val_chartElem hg hb)

/-- On `D₊(φ b) = Spec ℬ_{(φ b)}`, the morphism `Proj ℬ ⟶ Proj 𝒜` is
`Spec ℬ_{(φ b)} ⟶ Spec 𝒜_{(b)}`. -/
theorem basicOpen_ι_comp_map {hirr : irrelevant ℬ ≤ (irrelevant 𝒜).map φ}
    (hb : b ∈ 𝒜 d) (hd : 0 < d) :
    (Proj.basicOpen ℬ (φ b)).ι ≫ Proj.map φ hirr =
      (Proj.basicOpenIsoSpec ℬ (φ b) (φ.map_mem hb) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map φ b)) ≫ Proj.awayι 𝒜 b hb hd := by
  rw [← Proj.awayι_comp_map φ hirr hd b hb, ← Proj.basicOpenIsoSpec_inv_ι ℬ (φ b)
    (φ.map_mem hb) hd, Category.assoc, Iso.hom_inv_id_assoc]

/-- The opens `D₊(b)` for `b` of positive degree cover `Proj 𝒜`. -/
theorem iSup_basicOpen_hom_eq_top :
    (⨆ i : Σ i : PNat, 𝒜 i, Proj.basicOpen 𝒜 (i.2 : A)) = ⊤ := by
  rw [← (Proj.affineOpenCover 𝒜).openCover.iSup_opensRange]
  exact iSup_congr fun i ↦ (Proj.opensRange_awayι 𝒜 _ i.2.2 i.1.2).symm

/-- The restriction of `Proj ℬ ⟶ Proj 𝒜` over `D₊(b)` is an open immersion. -/
private theorem isOpenImmersion_morphismRestrict (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hirr : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) (hb : b ∈ 𝒜 d) (hd : 0 < d) :
    IsOpenImmersion (Proj.map φ hirr ∣_ Proj.basicOpen 𝒜 b) := by
  have := isOpenImmersion_specMap_awayMap h hg hb
  have : IsOpenImmersion ((Proj.map φ hirr ∣_ Proj.basicOpen 𝒜 b) ≫ (Proj.basicOpen 𝒜 b).ι) := by
    rw [morphismRestrict_ι, Proj.map_preimage_basicOpen, basicOpen_ι_comp_map hb hd]
    infer_instance
  exact IsOpenImmersion.of_comp _ (Proj.basicOpen 𝒜 b).ι

/-- If `φ : 𝒜 → ℬ` is a degreewise localization at an element of degree zero, `Proj ℬ ⟶ Proj 𝒜` is
an open immersion. -/
theorem isOpenImmersion_map (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hirr : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) :
    IsOpenImmersion (Proj.map φ hirr) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun i : Σ i : PNat, 𝒜 i ↦ Proj.basicOpen 𝒜 (i.2 : A)) iSup_basicOpen_hom_eq_top ?_
  intro i
  exact isOpenImmersion_morphismRestrict h hg hirr i.2.2 i.1.2

/-- If `φ : 𝒜 → ℬ` is a degreewise localization at `g`, the image of `Proj ℬ ⟶ Proj 𝒜` is `D₊(g)`.
-/
theorem opensRange_map (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hirr : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) :
    letI := isOpenImmersion_map h hg hirr
    (Proj.map φ hirr).opensRange = Proj.basicOpen 𝒜 g := by
  have hoi := isOpenImmersion_map h hg hirr
  refine Proj.opens_eq_of_awayι_preimage_eq 𝒜 fun {i} hi b hb ↦ ?_
  rw [Proj.awayι_preimage_basicOpen_zero 𝒜 b hb hi ⟨g, hg⟩,
    ← chartElem_eq_fromZeroRingHom hg hb]
  apply TopologicalSpace.Opens.ext
  refine Eq.trans ?_ (range_specMap_awayMap h hg hb)
  have key (z) : Proj.map φ hirr (Proj.awayι ℬ (φ b) (φ.map_mem hb) hi z) =
      Proj.awayι 𝒜 b hb hi (Spec.map (CommRingCat.ofHom (Away.map φ b)) z) := by
    rw [← Scheme.Hom.comp_apply, Proj.awayι_comp_map φ hirr hi b hb, Scheme.Hom.comp_apply]
  refine Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ : y ∈ Set.range (Proj.awayι ℬ (φ b) (φ.map_mem hb) hi) := by
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι ℬ (φ b) (φ.map_mem hb) hi,
        ← Proj.map_preimage_basicOpen φ hirr b]
      change (Proj.map φ hirr) y ∈ Proj.basicOpen 𝒜 b
      rw [hy, ← Proj.opensRange_awayι 𝒜 b hb hi]
      exact ⟨x, rfl⟩
    exact ⟨z, (Proj.awayι 𝒜 b hb hi).isOpenEmbedding.injective (by rw [← key, hy])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, key z⟩

end DCAG.ProjAway
