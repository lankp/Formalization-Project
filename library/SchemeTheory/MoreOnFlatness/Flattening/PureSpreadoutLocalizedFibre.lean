/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/PureSpreadoutLocalizedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissageUniverse
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.ModuleColimit
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.LinearMapDescent
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.SubringDescent
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent

/-!
# The closed fibre of a localization, and step 3 of Stacks 0AT8

The proof of Stacks 0AT8 chooses an element `s` of the multiplicative subset which absorbs every
other one modulo the closed fibre (that is step 2,
`AlgebraicGeometry.exists_mem_smul_mem_smul_top_of_isNoetherianRing_quotient`) and then needs the
consequence that *every* element of the multiplicative subset acts injectively on the closed fibre
of the module localized at `s`. This file supplies that consequence, together with the remaining
small inputs of steps 3 and 4 of the proof.

## Main results

* `AlgebraicGeometry.PureSpreadout.fibre_smul_mem_of_absorbing` is step 3 of the proof of Stacks
  0AT8, and `AlgebraicGeometry.PureSpreadout.fibre_smul_maximalIdeal_mem_of_absorbing` the same
  statement in the shape that `AlgebraicGeometry.PureSpreadout.nonempty_of_data` consumes.
* `IsLocalizedModule.of_comp_of_le` lets a localization at a submonoid be factored through a
  localization at a smaller submonoid: if `g ∘ f` is a localization at `S` and `f` one at
  `T ≤ S`, then `g` is a localization at `S`.

## Implementation notes

`Submodule.mem_smul_top_isLocalizedModule_iff` is `Mathlib`'s `Submodule.localized₀_smul`
together with `Submodule.localized₀_top`: the localization of `J • ⊤` is `J • ⊤`, and membership
in a `Submodule.localized₀` unfolds to the stated existential.

`fibre_smul_maximalIdeal_mem_of_absorbing` states the hypothesis and the conclusion over the
*local base ring* rather than over the algebra, the form in which
`AlgebraicGeometry.PureSpreadout.nonempty_of_data` takes its closed-fibre hypothesis. The
translation is `AlgebraicGeometry.PureSpreadout.mem_maximalIdeal_smul_top_iff`.

## References

* [Stacks Project, Tag 0AT8](https://stacks.math.columbia.edu/tag/0AT8)
* [Stacks Project, Tag 0AT6](https://stacks.math.columbia.edu/tag/0AT6)
-/

@[expose] public section

universe u v w

/-- **A localization at a submonoid factors through a localization at a smaller submonoid.** If
`g ∘ f` exhibits a localization at `S` and `f` a localization at `T ≤ S`, then `g` itself is a
localization at `S`. -/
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

end
