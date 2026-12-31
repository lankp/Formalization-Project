/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
import Preliminaries.MoreOnAlgebra.Tor.Presentation

/-!
# Morphisms which are isomorphisms over an open subset

Let $\pi \colon H \to S$ be an isomorphism over an open subset $U$ of $S$, and $y$ a point of $H$
over $U$. Then $\pi$ is flat at $y$, and its fibre through $y$ is the point $y$.

## Main results

* `AlgebraicGeometry.isPullback_fromSpecResidueField`: the fibre is a point.
* `AlgebraicGeometry.torIndependent_fromSpecResidueField`: the morphism is flat along it.

## References

* [Stacks Project, Tag 08IA](https://stacks.math.columbia.edu/tag/08IA)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {H S : Scheme.{u}} (π : H ⟶ S) (U : S.Opens) [IsIso (π ∣_ U)] (y : H) (hy : π y ∈ U)

private theorem isOpenImmersion_ι_comp : IsOpenImmersion ((π ⁻¹ᵁ U).ι ≫ π) := by
  rw [← morphismRestrict_ι]
  infer_instance

include hy

/-- A morphism which is an isomorphism over $U$ is an isomorphism on the local rings over $U$. -/
theorem isIso_stalkMap_of_isIso_morphismRestrict : IsIso (π.stalkMap y) := by
  have := isOpenImmersion_ι_comp π U
  let v : (π ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have h : IsIso (((π ⁻¹ᵁ U).ι ≫ π).stalkMap v) := inferInstance
  have h' : IsIso (π.stalkMap ((π ⁻¹ᵁ U).ι v) ≫ (π ⁻¹ᵁ U).ι.stalkMap v) :=
    Scheme.Hom.stalkMap_comp (π ⁻¹ᵁ U).ι π v ▸ h
  exact IsIso.of_isIso_comp_right (π.stalkMap ((π ⁻¹ᵁ U).ι v)) ((π ⁻¹ᵁ U).ι.stalkMap v)

/-- A morphism which is an isomorphism over $U$ is an isomorphism on the residue fields over $U$. -/
theorem isIso_residueFieldMap_of_isIso_morphismRestrict : IsIso (π.residueFieldMap y) := by
  have := isOpenImmersion_ι_comp π U
  let v : (π ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have h : IsIso (((π ⁻¹ᵁ U).ι ≫ π).residueFieldMap v) := inferInstance
  have h' : IsIso (π.residueFieldMap ((π ⁻¹ᵁ U).ι v) ≫ (π ⁻¹ᵁ U).ι.residueFieldMap v) :=
    Scheme.residueFieldMap_comp (π ⁻¹ᵁ U).ι π v ▸ h
  exact IsIso.of_isIso_comp_right (π.residueFieldMap ((π ⁻¹ᵁ U).ι v))
    ((π ⁻¹ᵁ U).ι.residueFieldMap v)

/-- **The fibre is a point**: the fibre through $y$ of a morphism which is an isomorphism over a
neighbourhood of the image of $y$ is the spectrum of the residue field of $y$. -/
theorem isPullback_fromSpecResidueField : IsPullback (H.fromSpecResidueField y)
    (Spec.map (π.residueFieldMap y)) π (S.fromSpecResidueField (π y)) := by
  have := isIso_residueFieldMap_of_isIso_morphismRestrict π U y hy
  have hσ : Set.range (S.fromSpecResidueField (π y)) ⊆ Set.range U.ι := by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι, Set.singleton_subset_iff]
    exact hy
  let σ := IsOpenImmersion.lift U.ι _ hσ
  have h₁ : IsPullback (σ ≫ inv (π ∣_ U)) (𝟙 _) (π ∣_ U) σ :=
    .of_vert_isIso ⟨by simp⟩
  have h₂ := h₁.paste_horiz (isPullback_morphismRestrict π U).flip
  rw [IsOpenImmersion.lift_fac] at h₂
  let c := Spec.map (π.residueFieldMap y)
  have hc : H.fromSpecResidueField y ≫ π = c ≫ S.fromSpecResidueField (π y) :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π y).symm
  have e : h₂.lift _ c hc = c := by simpa using h₂.lift_snd _ c hc
  refine .of_iso h₂ (asIso c).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, ← e]
    exact h₂.lift_fst _ c hc
  · simp [c]

/-- **Flatness along the fibre**: the morphism is Tor-independent from the point. -/
theorem torIndependent_fromSpecResidueField : TorIndependent (S.fromSpecResidueField (π y)) π := by
  refine TorIndependent.symm fun z x h ↦ ?_
  have hz : π z ∈ U := by
    have h₁ : S.fromSpecResidueField (π y) x = π y := Scheme.fromSpecResidueField_apply _ _
    exact h.trans h₁ ▸ hy
  let : Algebra (S.presheaf.stalk (π z)) (H.presheaf.stalk z) := (π.stalkMap z).hom.toAlgebra
  have := isIso_stalkMap_of_isIso_morphismRestrict π U z hz
  have : Module.Flat (S.presheaf.stalk (π z)) (H.presheaf.stalk z) :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (π.stalkMap z))
  intro p hp
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by lia⟩
  exact isZero_Tor_succ_of_flat _ _ k

end AlgebraicGeometry
