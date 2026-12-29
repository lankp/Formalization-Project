/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ProjRegrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal

/-!
# Changing the family in which a grading takes its values

A grading of a commutative ring `A` is a family `𝒜 : ι → σ` of subobjects of `A`, for any `σ`
satisfying `SetLike σ A` and `AddSubgroupClass σ A`. The same decomposition of `A` can therefore
be presented by families valued in different `σ`'s — most often by a family of additive subgroups
and by a family of submodules with the same carriers — and the resulting graded rings, their
homogeneous localizations and their projective spectra are then different terms of different
types.

This file supplies the comparison. Two families with the same carriers grade `A` in the same way,
the identity of `A` is a homomorphism of graded rings between them, and the induced morphism of
projective spectra is an isomorphism.

## Main definitions

* `DCAG.GradedRegrading.gradedRing` is the `GradedRing` structure transported along an equality
  of carriers.
* `DCAG.GradedRegrading.regrade` is the identity of `A`, read as a homomorphism of graded rings
  between two families with the same carriers.

## Main results

* `DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id`: the same irrelevant-ideal hypothesis
  for an arbitrary homomorphism of graded rings admitting a section.

## Implementation notes

The transported decomposition is built with `DirectSum.Decomposition.ofAddHom` from the
degreewise identity `𝒜 i →+ ℬ i`, exactly as `DCAG.GradedQuotient.decomposition` is built from
the degreewise quotient map; the two inverse conditions are checked on the generators of the
direct sum by `DirectSum.addHom_ext`.

A `GradedRing` structure is not an instance here, since neither family determines the other: the
transported structure is applied explicitly, or registered with `attribute [local instance]` in a
file that fixes both families.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry DirectSum Graded HomogeneousIdeal

universe u

namespace DCAG.GradedRegrading

/-! ### Transporting a grading -/

/-- A homomorphism of graded rings with a section satisfies the irrelevant-ideal hypothesis. -/
private theorem irrelevant_le_map_of_comp {A B σ τ : Type*} [CommRing A] [CommRing B] [SetLike σ A]
    [AddSubmonoidClass σ A] [SetLike τ B] [AddSubmonoidClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ} {g : ℬ →+*ᵍ 𝒜}
    (hfg : f.comp g = GradedRingHom.id ℬ) : ℬ₊ ≤ 𝒜₊.map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi x hx
  have hx' : f (g x) = x := congr($hfg x)
  exact hx' ▸ Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem 𝒜 hi (map_mem g hx))

/-! ### Homomorphisms of graded rings with a section -/

section Section

variable {A B σ τ : Type*} [CommRing A] [CommRing B] [SetLike σ A] [AddSubmonoidClass σ A]
  [SetLike τ B] [AddSubmonoidClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- **A homomorphism of graded rings with a section satisfies the irrelevant-ideal hypothesis of
`AlgebraicGeometry.Proj.map`.** A homogeneous element of positive degree of the target is the
image of its own preimage under the section, which is homogeneous of the same degree and hence
irrelevant. -/
theorem irrelevant_le_map_of_comp_eq_id {f : 𝒜 →+*ᵍ ℬ} {g : ℬ →+*ᵍ 𝒜}
    (hfg : f.comp g = GradedRingHom.id ℬ) : ℬ₊ ≤ 𝒜₊.map f :=
  irrelevant_le_map_of_comp hfg

end Section

end DCAG.GradedRegrading

end
