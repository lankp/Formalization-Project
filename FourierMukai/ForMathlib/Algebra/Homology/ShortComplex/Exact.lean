/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exact sequences and kernels

An exact sequence `0 ⟶ K ⟶ M ⟶ N` and a monomorphism `N ⟶ R'` exhibit `K` as the kernel of the
composite `M ⟶ R'`.  This file compares two objects that are kernels of the same morphism in this
way.

## Main definitions

* `CategoryTheory.ShortComplex.Exact.isoOfMono`: the isomorphism `K ≅ K'` for exact sequences
  `0 ⟶ K ⟶ M ⟶ N` and `0 ⟶ K' ⟶ R ⟶ R'`, an isomorphism `M ≅ R` and a monomorphism `N ⟶ R'`
  that form a commutative square.
-/

namespace CategoryTheory.ShortComplex.Exact

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C]

/-- Let `0 ⟶ K ⟶ M ⟶ N` and `0 ⟶ K' ⟶ R ⟶ R'` be exact, `w : M ≅ R` an isomorphism and
`c : N ⟶ R'` a monomorphism with `S.g ≫ c = w.hom ≫ T.g`.  Then `K ≅ K'`: both are the kernel of
`R ⟶ R'`. -/
noncomputable def isoOfMono {S T : ShortComplex C} (hS : S.Exact) (hT : T.Exact) [Mono S.f]
    [Mono T.f] (w : S.X₂ ≅ T.X₂) (c : S.X₃ ⟶ T.X₃) [Mono c]
    (h : S.g ≫ c = w.hom ≫ T.g) : S.X₁ ≅ T.X₁ :=
  let S' : ShortComplex C := ShortComplex.mk (S.f ≫ w.hom) T.g
    (by rw [Category.assoc, ← h, S.zero_assoc, zero_comp])
  have := hS.hasHomology
  let φ : S ⟶ S' := { τ₁ := 𝟙 _, τ₂ := w.hom, τ₃ := c, comm₁₂ := by simp [S'], comm₂₃ := h.symm }
  have : Mono S'.f := inferInstanceAs (Mono (S.f ≫ w.hom))
  have : S'.HasHomology := hasHomology_of_epi_of_isIso_of_mono φ
  have hS' : S'.Exact := (exact_iff_of_epi_of_isIso_of_mono φ).1 hS
  hS'.fIsKernel.conePointUniqueUpToIso hT.fIsKernel

end CategoryTheory.ShortComplex.Exact
