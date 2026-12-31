/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/ExtendScalarsTensorFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor product of an extension of scalars with a module flat over the base ring

Let `φ : R →+* A` be a homomorphism of commutative rings and `M` an `A`-module that is flat over
`R`. Then the functor `N ↦ M ⊗_A (A ⊗_R N)` from `R`-modules to `A`-modules is exact.

## Main results

* `ModuleCat.preservesFiniteLimits_extendScalars_comp_tensorLeft`,
  `ModuleCat.preservesFiniteColimits_extendScalars_comp_tensorLeft`: this functor preserves finite
  limits and finite colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace ModuleCat

variable {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) (M : ModuleCat.{u} A)

/-- The functor `N ↦ M ⊗_A (A ⊗_R N)` preserves finite colimits. -/
theorem preservesFiniteColimits_extendScalars_comp_tensorLeft :
    PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} φ ⋙
      (curriedTensor (ModuleCat.{u} A)).obj M) := by
  have : PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars.{u, u, u} φ) :=
    (ModuleCat.extendRestrictScalarsAdj φ).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{u} A)).obj M) :=
    (ihom.adjunction M).leftAdjoint_preservesColimits
  exact comp_preservesFiniteColimits _ _

/-- If `M` is flat over `R` and `f` is injective, then `M ⊗_A (A ⊗_R f)` is injective. -/
theorem injective_extendScalars_comp_tensorLeft_map
    (hM : letI : Module R M := Module.compHom M φ; Module.Flat R M)
    {N N' : ModuleCat.{u} R} (f : N ⟶ N') (hf : Function.Injective f.hom) :
    Function.Injective ((ModuleCat.extendScalars.{u, u, u} φ ⋙
      (curriedTensor (ModuleCat.{u} A)).obj M).map f).hom := by
  let : Algebra R A := φ.toAlgebra
  let : Module R M := Module.compHom M φ
  have : IsScalarTower R A M := ⟨fun r a m => by
    change (φ r * a) • m = φ r • (a • m)
    rw [mul_smul]⟩
  change Function.Injective (⇑(TensorProduct.AlgebraTensorModule.lTensor A M
    (TensorProduct.AlgebraTensorModule.lTensor A A f.hom)))
  have hnat := TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange R A A (M := M) f.hom
  have hinj : Function.Injective (TensorProduct.AlgebraTensorModule.lTensor A M f.hom) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.hom hf
  intro x y hxy
  have h' : (TensorProduct.AlgebraTensorModule.lTensor A M f.hom ∘ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M N).toLinearMap) x =
      (TensorProduct.AlgebraTensorModule.lTensor A M f.hom ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M N).toLinearMap) y := by
    rw [hnat, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M N).injective (hinj h')

/-- If `M` is flat over `R`, then the functor `N ↦ M ⊗_A (A ⊗_R N)` preserves finite limits. -/
theorem preservesFiniteLimits_extendScalars_comp_tensorLeft
    (hM : letI : Module R M := Module.compHom M φ; Module.Flat R M) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ ⋙
      (curriedTensor (ModuleCat.{u} A)).obj M) := by
  have := preservesFiniteColimits_extendScalars_comp_tensorLeft φ M
  have hbiprod : PreservesBinaryBiproducts (ModuleCat.extendScalars.{u, u, u} φ ⋙
      (curriedTensor (ModuleCat.{u} A)).obj M) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have hadd : (ModuleCat.extendScalars.{u, u, u} φ ⋙
      (curriedTensor (ModuleCat.{u} A)).obj M).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun σ hσ => ⟨?_, ?_⟩
  · have := hσ.epi_g
    exact hσ.exact.map_of_epi_of_preservesCokernel (ModuleCat.extendScalars.{u, u, u} φ ⋙
      (curriedTensor (ModuleCat.{u} A)).obj M) inferInstance inferInstance
  · have hmono := hσ.mono_f
    rw [ModuleCat.mono_iff_injective]
    exact injective_extendScalars_comp_tensorLeft_map φ M hM σ.f
      ((ModuleCat.mono_iff_injective _).1 hmono)

end ModuleCat
