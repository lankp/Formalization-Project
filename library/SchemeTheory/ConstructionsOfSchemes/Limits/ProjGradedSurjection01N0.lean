/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProjGradedSurjection01N0.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps

/-!
# Surjective homomorphisms of graded rings

A surjective homomorphism of graded rings is surjective in every degree, and the irrelevant ideal of
the target is contained in the image of that of the source. So it induces a morphism on all of
`Proj` of the target [Stacks, Tag 01N0].

## Main results

* `gradedAddHom_surjective_of_surjective`: a surjective homomorphism of graded rings is surjective
  in every degree.
* `irrelevant_le_map_of_surjective`: for a surjective homomorphism of graded rings the irrelevant
  ideal of the target is contained in the image of that of the source, the hypothesis of `Proj.map`.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public section

open HomogeneousIdeal
open scoped Graded

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A homogeneous element of the target of a surjective graded homomorphism has a homogeneous
preimage of the same degree. -/
private theorem exists_mem_map_eq_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {i : ℕ} {b : B} (hb : b ∈ ℬ i) : ∃ a ∈ 𝒜 i, f a = b := by
  obtain ⟨a, ha⟩ := hf b
  exact ⟨DirectSum.decompose 𝒜 a i, SetLike.coe_mem _, by
    rw [GradedRingHom.map_directSumDecompose, ha, DirectSum.decompose_of_mem_same ℬ hb]⟩

/-- A surjective homomorphism of graded rings is surjective in every degree. -/
theorem gradedAddHom_surjective_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    (i : ℕ) : Function.Surjective (f.gradedAddHom i) := by
  intro b
  obtain ⟨a, ha, hab⟩ := exists_mem_map_eq_of_surjective f hf b.2
  exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

/-- For a surjective homomorphism of graded rings the irrelevant ideal of the target is contained in
the image of that of the source, the hypothesis of `Proj.map`. -/
theorem irrelevant_le_map_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    ℬ₊ ≤ 𝒜₊.map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi x hx
  obtain ⟨a, ha, rfl⟩ := exists_mem_map_eq_of_surjective f hf hx
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ hi ha)

end AlgebraicGeometry.Proj

end
