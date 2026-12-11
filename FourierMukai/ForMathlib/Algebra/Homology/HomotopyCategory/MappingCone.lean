/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.Linear

/-!
# Iterated mapping cones of scalar multiplications commute

For a cochain complex `K` over an `R`-linear preadditive category and scalars `b c : R`, the
mapping cones of the scalar multiplications satisfy

`cone(c • 𝟙, cone(b • 𝟙, K)) ≅ cone(b • 𝟙, cone(c • 𝟙, K))`.

Both are the total complex of the square of `b` and `c` on `K`; the isomorphism exchanges the
two middle summands, with a sign on the top summand, and its inverse is the same construction
with `b` and `c` exchanged.  This is the chain-level fact behind the reordering of the factors
of a finite Koszul object.

## Main definitions

* `CochainComplex.mappingCone.smulCone`: the mapping cone of `b • 𝟙 K`.
* `CochainComplex.mappingCone.smulConeSwapIso`: the isomorphism
  `cone(c • 𝟙, cone(b • 𝟙, K)) ≅ cone(b • 𝟙, cone(c • 𝟙, K))`.

## Implementation notes

The maps are built with `CochainComplex.mappingCone.desc`.
-/

namespace CochainComplex.mappingCone

open CategoryTheory CategoryTheory.Limits HomComplex

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [HasBinaryBiproducts C]

/-- The mapping cone of the multiplication by the scalar `b` on `K`. -/
noncomputable abbrev smulCone (b : R) (K : CochainComplex C ℤ) : CochainComplex C ℤ :=
  mappingCone (b • 𝟙 K)

variable (K : CochainComplex C ℤ) (b c : R)

/-- The map `cone(b, K) ⟶ cone(b, cone(c, K))` induced by `inr : K ⟶ cone(c, K)`. -/
noncomputable def smulConeMap : smulCone b K ⟶ smulCone b (smulCone c K) :=
  mappingCone.desc (b • 𝟙 K)
    ((Cochain.ofHom (mappingCone.inr (c • 𝟙 K))).comp (mappingCone.inl (b • 𝟙 (smulCone c K)))
      (zero_add _))
    (mappingCone.inr (c • 𝟙 K) ≫ mappingCone.inr (b • 𝟙 (smulCone c K))) (by
      rw [δ_ofHom_comp, mappingCone.δ_inl, Cochain.ofHom_comp, ← Cochain.ofHom_comp]
      simp [Linear.smul_comp])

/-- The cochain `cone(b, K) ⟶ cone(b, cone(c, K))` of degree `-1` from which the swap is built. -/
noncomputable def smulConeSwapCochain : Cochain (smulCone b K) (smulCone b (smulCone c K)) (-1) :=
  -(mappingCone.fst (b • 𝟙 K)).1.comp ((mappingCone.inl (c • 𝟙 K)).comp
      (mappingCone.inl (b • 𝟙 (smulCone c K))) (show (-1 : ℤ) + -1 = -2 by norm_num))
      (show (1 : ℤ) + -2 = -1 by norm_num) +
    (mappingCone.snd (b • 𝟙 K)).comp ((mappingCone.inl (c • 𝟙 K)).comp
      (Cochain.ofHom (mappingCone.inr (b • 𝟙 (smulCone c K)))) (add_zero _)) (zero_add _)

lemma δ_smulConeSwapCochain :
    δ (-1) 0 (smulConeSwapCochain K b c) =
      Cochain.ofHom ((c • 𝟙 (smulCone b K)) ≫ smulConeMap K b c) := by
  simp only [smulConeSwapCochain, δ_add, δ_neg]
  rw [δ_comp _ _ _ 2 (-1) 0 (by norm_num) (by norm_num) (by norm_num),
    δ_comp _ _ _ 0 0 (-1) (by norm_num) (by norm_num) (by norm_num),
    δ_zero_cochain_comp _ _ 0 (by norm_num),
    δ_comp_zero_cochain _ _ 0 (by norm_num)]
  simp only [Cocycle.δ_eq_zero, mappingCone.δ_inl, mappingCone.δ_snd, δ_ofHom, Cochain.zero_comp,
    Cochain.comp_zero, smul_zero, add_zero, zero_add]
  rw [mappingCone.ext_cochain_from_iff _ (-1) 0 (by norm_num)]
  constructor
  · simp [smulConeMap, Cochain.comp_add, Cochain.comp_neg, Cochain.comp_smul]
  · simp [smulConeMap, Cochain.comp_add, Cochain.comp_neg, Cochain.comp_smul]

/-- The swap `cone(c, cone(b, K)) ⟶ cone(b, cone(c, K))`. -/
noncomputable def smulConeSwap : smulCone c (smulCone b K) ⟶ smulCone b (smulCone c K) :=
  mappingCone.desc (c • 𝟙 (smulCone b K)) (smulConeSwapCochain K b c) (smulConeMap K b c)
    (δ_smulConeSwapCochain K b c)

lemma smulConeMap_smulConeSwap :
    smulConeMap K b c ≫ smulConeSwap K c b = mappingCone.inr (c • 𝟙 (smulCone b K)) := by
  apply Cochain.ofHom_injective
  rw [mappingCone.ext_cochain_from_iff _ (-1) 0 (by norm_num)]
  constructor
  · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain, smulConeMap,
      mappingCone.inl_desc, Cochain.comp_assoc_of_first_is_zero_cochain, smulConeSwap,
      mappingCone.inl_desc]
    simp [smulConeSwapCochain]
  · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
    congr 1
    simp [smulConeMap, smulConeSwap]

lemma smulConeSwap_smulConeSwap : smulConeSwap K b c ≫ smulConeSwap K c b = 𝟙 _ := by
  apply Cochain.ofHom_injective
  rw [mappingCone.ext_cochain_from_iff _ (-1) 0 (by norm_num)]
  constructor
  · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain]
    simp only [smulConeSwap, mappingCone.inl_desc]
    rw [mappingCone.ext_cochain_from_iff _ (-2) (-1) (by norm_num)]
    constructor
    · simp [smulConeSwapCochain, smulConeMap, Cochain.comp_add, Cochain.comp_neg]
    · simp [smulConeSwapCochain, smulConeMap, Cochain.comp_add, Cochain.comp_neg]
  · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
    congr 1
    rw [smulConeSwap, mappingCone.inr_desc_assoc, smulConeMap_smulConeSwap, Category.comp_id]

/-- Iterated mapping cones of scalar multiplications commute:
`cone(c • 𝟙, cone(b • 𝟙, K)) ≅ cone(b • 𝟙, cone(c • 𝟙, K))`. -/
noncomputable def smulConeSwapIso : smulCone c (smulCone b K) ≅ smulCone b (smulCone c K) where
  hom := smulConeSwap K b c
  inv := smulConeSwap K c b
  hom_inv_id := smulConeSwap_smulConeSwap K b c
  inv_hom_id := smulConeSwap_smulConeSwap K c b

end CochainComplex.mappingCone
