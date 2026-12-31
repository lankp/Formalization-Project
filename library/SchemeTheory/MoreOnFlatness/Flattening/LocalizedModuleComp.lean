/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/PureSpreadoutLocalizedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localizations of modules in two steps

## Main results

* `IsLocalizedModule.of_comp_of_le`: let `T ≤ S` be submonoids and `f` a localization of a module at
  `T`. If `g ∘ f` is a localization at `S`, then so is `g`.

## References

* [Stacks Project, Tag 0AT8](https://stacks.math.columbia.edu/tag/0AT8)
-/

@[expose] public section

universe u v w

/-- Let `T ≤ S` be submonoids and `f` a localization of a module at `T`.  If `g ∘ f` is a
localization at `S`, then so is `g`. -/
theorem IsLocalizedModule.of_comp_of_le {B : Type u} [CommRing B] {T S : Submonoid B} (hTS : T ≤ S)
    {N₀ : Type v} {M₁ : Type w} {M₂ : Type*} [AddCommGroup N₀] [Module B N₀] [AddCommGroup M₁]
    [Module B M₁] [AddCommGroup M₂] [Module B M₂] (f : N₀ →ₗ[B] M₁) (g : M₁ →ₗ[B] M₂)
    [IsLocalizedModule T f] [IsLocalizedModule S (g ∘ₗ f)] : IsLocalizedModule S g where
  map_units u := IsLocalizedModule.map_units (g ∘ₗ f) u
  surj y := by
    obtain ⟨⟨n, u⟩, hu⟩ := IsLocalizedModule.surj S (g ∘ₗ f) y
    exact ⟨⟨f n, u⟩, hu⟩
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨⟨n₁, a₁⟩, hx₁⟩ := IsLocalizedModule.mk'_surjective T f x₁
    obtain ⟨⟨n₂, a₂⟩, hx₂⟩ := IsLocalizedModule.mk'_surjective T f x₂
    simp only [Function.uncurry_apply_pair] at hx₁ hx₂
    subst hx₁ hx₂
    have h1 : ∀ (n : N₀) (a : T), (a : B) • IsLocalizedModule.mk' f n a = f n :=
      IsLocalizedModule.mk'_cancel' f
    have e : ∀ (n : N₀) (a b : T), ((b : B) * a) • IsLocalizedModule.mk' f n a = f ((b : B) • n) :=
      fun n a b ↦ by rw [mul_smul, h1, map_smul]
    have hgf : (g ∘ₗ f) ((a₂ : B) • n₁) = (g ∘ₗ f) ((a₁ : B) • n₂) := by
      simp only [LinearMap.comp_apply]
      rw [← e n₁ a₁ a₂, ← e n₂ a₂ a₁, mul_comm (a₁ : B), map_smul, map_smul, h]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) hgf
    have hthis : (c : B) • (a₂ : B) • f n₁ = (c : B) • (a₁ : B) • f n₂ := by
      simpa only [Submonoid.smul_def, map_smul] using congrArg f hc
    refine ⟨c * ⟨(a₂ : B) * a₁, S.mul_mem (hTS a₂.2) (hTS a₁.2)⟩, ?_⟩
    simp only [Submonoid.smul_def, mul_smul]
    rwa [h1, smul_comm (a₂ : B) (a₁ : B), h1]
