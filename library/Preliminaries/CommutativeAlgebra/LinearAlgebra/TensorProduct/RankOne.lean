/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor products with a free module of rank one

Let `σ` be an isomorphism from a commutative ring `K₁` to a commutative ring `K₂`, let `H₁` be a
free module of rank one over `K₁`, and `j` an isomorphism from `H₁` to a module `H₂` over `K₂` that
is linear along `σ`.

## Main results

* `TensorProduct.existsUnique_addEquiv_tmul`: every isomorphism from `H₁ ⊗ W₁` to `H₂ ⊗ W₂` that is
  linear along `σ` is the tensor product of `j` with a unique isomorphism from `W₁` to `W₂`.

## Tags

tensor product, semilinear map
-/

public section

open TensorProduct

namespace TensorProduct

/-- If `e` is a basis of `H`, then `w ↦ e ⊗ w` is a bijection from `W` to `H ⊗ W`. -/
theorem bijective_mk_of_bijective_smul {K H W : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup W] [Module K W] {e : H} (he : Function.Bijective fun c : K ↦ c • e) :
    Function.Bijective (mk K H W e) := by
  let t : K ≃ₗ[K] H := .ofBijective (LinearMap.toSpanSingleton K H e) he
  convert ((TensorProduct.lid K W).symm ≪≫ₗ TensorProduct.congr t (.refl K W)).bijective using 1
  funext w
  have h : t 1 = e := one_smul K e
  simp [h]

/-- **Isomorphisms of tensor products with a free module of rank one.**  Let `H₁` have a basis `e`
over `K₁`, and let `j : H₁ → H₂` be an isomorphism that is linear along `σ : K₁ ≃ K₂`.  Then every
isomorphism from `H₁ ⊗ W₁` to `H₂ ⊗ W₂` that is linear along `σ` is the tensor product of `j` with a
unique isomorphism from `W₁` to `W₂`. -/
theorem existsUnique_addEquiv_tmul {K₁ K₂ H₁ H₂ W₁ W₂ : Type*} [CommRing K₁] [CommRing K₂]
    [AddCommGroup H₁] [Module K₁ H₁] [AddCommGroup H₂] [Module K₂ H₂] [AddCommGroup W₁]
    [Module K₁ W₁] [AddCommGroup W₂] [Module K₂ W₂] (σ : K₁ ≃+* K₂) (j : H₁ ≃+ H₂)
    (hj : ∀ c x, j (c • x) = σ c • j x) {e : H₁} (he : Function.Bijective fun c : K₁ ↦ c • e)
    (h : H₁ ⊗[K₁] W₁ ≃+ H₂ ⊗[K₂] W₂) (hh : ∀ c z, h (c • z) = σ c • h z) :
    ∃! ψ : W₁ ≃+ W₂, (∀ c w, ψ (c • w) = σ c • ψ w) ∧ ∀ x w, h (x ⊗ₜ w) = j x ⊗ₜ ψ w := by
  have he₂ : Function.Bijective fun c : K₂ ↦ c • j e := by
    refine (Function.Bijective.of_comp_iff _ σ.bijective).mp ?_
    convert j.bijective.comp he using 1
    exact funext fun c ↦ (hj c e).symm
  let t₁ := AddEquiv.ofBijective (mk K₁ H₁ W₁ e) (bijective_mk_of_bijective_smul he)
  let t₂ := AddEquiv.ofBijective (mk K₂ H₂ W₂ (j e)) (bijective_mk_of_bijective_smul he₂)
  let ψ := t₁.trans (h.trans t₂.symm)
  have hψ (w : W₁) : j e ⊗ₜ ψ w = h (e ⊗ₜ w) := t₂.apply_symm_apply _
  have hσ (c : K₁) (w : W₁) : ψ (c • w) = σ c • ψ w :=
    t₂.injective ((hψ _).trans (by rw [tmul_smul, hh, ← hψ]; exact (tmul_smul _ _ _).symm))
  refine ⟨ψ, ⟨hσ, fun x w ↦ ?_⟩, fun ψ' h' ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := he.2 x
    simp only [hj, smul_tmul, ← hσ, hψ, tmul_smul]
  · ext w
    exact t₂.injective ((h'.2 e w).symm.trans (hψ w).symm)

end TensorProduct
