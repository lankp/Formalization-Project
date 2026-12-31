/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Elements of `𝔪 M` under base change

## Main results

* `DCAG.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv`: a linear equivalence `M ≃ N`
  identifies `I • M` with `I • N`.
* `DCAG.NonvanishingPullback.mem_maximalIdeal_smul_iff_one_tmul`: for a local homomorphism `A → B`
  of local rings, `m` is in `𝔪_A M` if and only if `1 ⊗ m` is in `𝔪_B (B ⊗_A M)`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace DCAG.NonvanishingPullback

/-- A linear map sends `I • ⊤` into `I • ⊤`. -/
private theorem apply_mem_ideal_smul_top {R M N : Type u} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (I : Ideal R)
    (e : M →ₗ[R] N) {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    e x ∈ I • (⊤ : Submodule R N) := by
  have h : I • (⊤ : Submodule R M) ≤ Submodule.comap e (I • (⊤ : Submodule R N)) := by
    rw [Submodule.smul_le]
    intro r hr m _
    simpa only [Submodule.mem_comap, map_smul] using
      Submodule.smul_mem_smul hr (Submodule.mem_top (x := e m))
  exact h hx

/-- Let `e : M ≃ N` be linear.  Then `x` is in `I • M` if and only if `e x` is in `I • N`. -/
theorem mem_ideal_smul_top_iff_of_linearEquiv {R M N : Type u} [CommSemiring R]
    [AddCommMonoid M] [instM : Module R M] [AddCommMonoid N] [instN : Module R N] (I : Ideal R)
    (e : M ≃ₗ[R] N) (x : M) :
    x ∈ I • (⊤ : Submodule R M) ↔ e x ∈ I • (⊤ : Submodule R N) :=
  ⟨apply_mem_ideal_smul_top I e.toLinearMap, fun h ↦ by
    simpa using apply_mem_ideal_smul_top I e.symm.toLinearMap h⟩

/-- An element `m` is in `𝔪 M` if and only if `1 ⊗ m = 0` over the residue field. -/
private theorem mem_maximalIdeal_smul_top_iff_one_tmul_eq_zero {R M : Type u} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] (m : M) :
    m ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ↔
      (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] m = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero,
    ← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (IsLocalRing.maximalIdeal R) m,
    (TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal R)).map_eq_zero_iff]
  exact Iff.rfl

/-- Let `A → B` be a local homomorphism of local rings and `M` an `A`-module.  Then `m` is in `𝔪_A
M` if and only if `1 ⊗ m` is in `𝔪_B (B ⊗_A M)`. -/
theorem mem_maximalIdeal_smul_iff_one_tmul {A B M : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [instAlg : Algebra A B] [instLoc : IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [instMod : Module A M] (m : M) :
    m ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A M) ↔
      (1 : B) ⊗ₜ[A] m ∈
        IsLocalRing.maximalIdeal B • (⊤ : Submodule B (B ⊗[A] M)) := by
  have hviaB : (1 : IsLocalRing.ResidueField B) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) = 0 ↔
      (1 : IsLocalRing.ResidueField B) ⊗ₜ[A] m = 0 := by
    rw [← TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul A B
      (IsLocalRing.ResidueField B) (1 : IsLocalRing.ResidueField B) m,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B (IsLocalRing.ResidueField B)
        (IsLocalRing.ResidueField B) M).symm.map_eq_zero_iff]
  have hviaK : (1 : IsLocalRing.ResidueField B) ⊗ₜ[A] m = 0 ↔
      (1 : IsLocalRing.ResidueField B) ⊗ₜ[IsLocalRing.ResidueField A]
        ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) = 0 := by
    rw [← TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul A
      (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)
      (1 : IsLocalRing.ResidueField B) m,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField B) M).symm.map_eq_zero_iff]
  have hfaith : (1 : IsLocalRing.ResidueField B) ⊗ₜ[IsLocalRing.ResidueField A]
      ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) = 0 ↔
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m = 0 :=
    Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := IsLocalRing.ResidueField A)
      (M := IsLocalRing.ResidueField A ⊗[A] M) (A := IsLocalRing.ResidueField B) _
  exact (mem_maximalIdeal_smul_top_iff_one_tmul_eq_zero m).trans
    (((hfaith.symm.trans hviaK.symm).trans hviaB.symm).trans
      (mem_maximalIdeal_smul_top_iff_one_tmul_eq_zero ((1 : B) ⊗ₜ[A] m)).symm)

end DCAG.NonvanishingPullback

end
