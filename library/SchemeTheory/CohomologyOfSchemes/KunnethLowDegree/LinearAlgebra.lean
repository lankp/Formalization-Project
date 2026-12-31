/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/LinearAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Injectivity by a count of dimensions

## Main results

* `injective_prod_of_finrank_le`: if `V` contains images of `A` and `B` that are separated by `Φ₁`
  and `Φ₂`, and `dim V ≤ dim A + dim B`, then `(Φ₁, Φ₂)` is injective. -/

@[expose] public section

namespace DCAG.KunnethLowDegree

variable {k A B V V₁ V₂ : Type*} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]
  [AddCommGroup V₁] [AddCommGroup V₂] [Module k A] [Module k B] [Module k V]

/-- Let `s₁ : A ⟶ V` and `s₂ : B ⟶ V` be linear maps of finite dimensional vector spaces, and `Φ₁`,
`Φ₂` additive maps on `V` such that `Φᵢ ∘ sᵢ` is injective and `Φᵢ ∘ sⱼ = 0` for `i ≠ j`.  If
`dim V ≤ dim A + dim B`, then `(Φ₁, Φ₂)` is injective. -/
theorem injective_prod_of_finrank_le [FiniteDimensional k A] [FiniteDimensional k B]
    [FiniteDimensional k V] (s₁ : A →ₗ[k] V) (s₂ : B →ₗ[k] V) (Φ₁ : V →+ V₁) (Φ₂ : V →+ V₂)
    (h₁ : Function.Injective (Φ₁ ∘ s₁)) (h₂ : Function.Injective (Φ₂ ∘ s₂))
    (h₁₂ : ∀ b, Φ₁ (s₂ b) = 0) (h₂₁ : ∀ a, Φ₂ (s₁ a) = 0)
    (hdim : Module.finrank k V ≤ Module.finrank k A + Module.finrank k B) :
    Function.Injective (fun v ↦ (Φ₁ v, Φ₂ v)) := by
  have hs : Function.Injective (s₁.coprod s₂) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [LinearMap.coprod_apply] at hab
    exact Prod.ext (h₁ (by simpa [h₁₂] using congrArg Φ₁ hab))
      (h₂ (by simpa [h₂₁] using congrArg Φ₂ hab))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hs)
      (by rwa [Module.finrank_prod]))).mp hs
  intro v w hvw
  obtain ⟨⟨a, b⟩, rfl⟩ := hsurj v
  obtain ⟨⟨a', b'⟩, rfl⟩ := hsurj w
  simp only [Prod.mk.injEq, LinearMap.coprod_apply, map_add, h₁₂, h₂₁, add_zero,
    zero_add] at hvw
  rw [h₁ hvw.1, h₂ hvw.2]

end DCAG.KunnethLowDegree
