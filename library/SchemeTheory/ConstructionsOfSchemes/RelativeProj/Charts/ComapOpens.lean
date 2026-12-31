/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Bijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.ProjAway

/-!
# The points of `Proj` of a degreewise localization

Let `φ : 𝒜 → ℬ` be a graded ring map that is the localization at an element `g` of degree zero in
every degree.  Then `Proj ℬ` maps homeomorphically to the open of `Proj 𝒜` where `g` does not
vanish.

## Main definitions

* `DCAG.ProjTwistComparison.imageOpens`: the image in `Proj 𝒜` of an open of `Proj ℬ`.
* `DCAG.ProjTwistComparison.comapRestrict`: the map from the inverse image of an open to the open.

## Main results

* `DCAG.ProjTwistComparison.injective_comapFun` and `DCAG.ProjTwistComparison.exists_comapFun_eq`:
  `Proj ℬ` maps bijectively to the points of `Proj 𝒜` at which `g` does not vanish.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjTwistComparison

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (φ : 𝒜 →+*ᵍ ℬ) {g : A}

/-- The map `Proj ℬ → Proj 𝒜` is an open embedding. -/
private theorem isOpenEmbedding_comapFun (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) :
    Topology.IsOpenEmbedding (ProjectiveSpectrum.comapFun φ hφ) := by
  have hoi := DCAG.ProjAway.isOpenImmersion_map h hg hφ
  exact (AlgebraicGeometry.Proj.map φ hφ).isOpenEmbedding

/-- If `y` maps to `x`, the prime ideal of `x` is the inverse image of that of `y`. -/
theorem ideal_eq_comap_of_comapFun_eq (hφ : ℬ₊ ≤ 𝒜₊.map φ) {x : ProjectiveSpectrum 𝒜}
    {y : ProjectiveSpectrum ℬ} (hxy : ProjectiveSpectrum.comapFun φ hφ y = x) :
    x.asHomogeneousIdeal.toIdeal = y.asHomogeneousIdeal.toIdeal.comap φ.toRingHom := by
  subst hxy
  rfl

/-- The map `Proj ℬ → Proj 𝒜` is injective. -/
theorem injective_comapFun (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) :
    Function.Injective (ProjectiveSpectrum.comapFun φ hφ) :=
  (isOpenEmbedding_comapFun φ h hg hφ).injective

/-- Every point of `Proj 𝒜` at which `g` does not vanish is the image of a point of `Proj ℬ`. -/
theorem exists_comapFun_eq (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) {x : ProjectiveSpectrum 𝒜}
    (hx : g ∉ x.asHomogeneousIdeal) :
    ∃ y : ProjectiveSpectrum ℬ, ProjectiveSpectrum.comapFun φ hφ y = x := by
  have hoi := DCAG.ProjAway.isOpenImmersion_map h hg hφ
  have hmem : x ∈ (AlgebraicGeometry.Proj.map φ hφ).opensRange := by
    rw [DCAG.ProjAway.opensRange_map h hg hφ]
    exact (AlgebraicGeometry.Proj.mem_basicOpen 𝒜 g x).mpr hx
  exact hmem

/-- The map `Proj ℬ → Proj 𝒜` is open. -/
theorem isOpenMap_comapFun (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) :
    IsOpenMap (ProjectiveSpectrum.comapFun φ hφ) :=
  (isOpenEmbedding_comapFun φ h hg hφ).isOpenMap

/-- The image in `Proj 𝒜` of an open of `Proj ℬ`. -/
def imageOpens (h : DCAG.GradedLocalization.IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hφ : ℬ₊ ≤ 𝒜₊.map φ) (V : Opens (ProjectiveSpectrum.top ℬ)) :
    Opens (ProjectiveSpectrum.top 𝒜) :=
  ⟨ProjectiveSpectrum.comapFun φ hφ '' V.1, isOpenMap_comapFun φ h hg hφ V.1 V.2⟩

/-- A point lies in `imageOpens φ h hg hφ V` if and only if it is the image of a point of `V`. -/
theorem mem_imageOpens (h : DCAG.GradedLocalization.IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hφ : ℬ₊ ≤ 𝒜₊.map φ) (V : Opens (ProjectiveSpectrum.top ℬ))
    {x : ProjectiveSpectrum.top 𝒜} :
    x ∈ imageOpens φ h hg hφ V ↔ ∃ y ∈ V, ProjectiveSpectrum.comapFun φ hφ y = x :=
  Iff.rfl

/-- The map from the inverse image of an open `W` of `Proj 𝒜` to `W`. -/
def comapRestrict (hφ : ℬ₊ ≤ 𝒜₊.map φ) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (y : W.comap (ProjectiveSpectrum.comap φ hφ)) : W :=
  ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩

/-- If `g` does not vanish on `W`, the map from the inverse image of `W` to `W` is surjective. -/
theorem surjective_comapRestrict (h : DCAG.GradedLocalization.IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hφ : ℬ₊ ≤ 𝒜₊.map φ) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Surjective (comapRestrict φ hφ W) := by
  intro x
  obtain ⟨y, hy⟩ := exists_comapFun_eq φ h hg hφ (hW x)
  exact ⟨⟨y, show ProjectiveSpectrum.comapFun φ hφ y ∈ W from hy ▸ x.2⟩, Subtype.ext hy⟩

end DCAG.ProjTwistComparison
