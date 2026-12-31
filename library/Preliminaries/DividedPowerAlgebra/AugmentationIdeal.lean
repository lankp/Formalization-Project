/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/AugmentationIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.DividedPowerAlgebra.Init

/-!
# The augmentation of the divided power algebra

The augmentation of $\Gamma_R(M)$ is the $R$-algebra map $\Gamma_R(M) \to R$ that kills the
divided powers of positive degree.

## Main definitions

* `DividedPowerAlgebra.augmentation`: the augmentation `Γ_R(M) →ₐ[R] R`.

## References

* [Stacks Project, Tag 07H5](https://stacks.math.columbia.edu/tag/07H5)
-/

@[expose] public section

namespace DividedPowerAlgebra

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

variable (R M) in
/-- The augmentation `Γ_R(M) →ₐ[R] R` of the divided power algebra, which kills the divided powers
of positive degree. -/
noncomputable def augmentation : DividedPowerAlgebra R M →ₐ[R] R :=
  lift (dividedPowersBot R) 0 (fun _ ↦ by simp)

/-- The augmentation sends `dp R n m` to `1` if `n = 0` and to `0` otherwise. -/
theorem augmentation_dp (n : ℕ) (m : M) :
    augmentation R M (dp R n m) = if n = 0 then 1 else 0 := by
  classical
  rw [augmentation, lift_apply_dp]
  simp [dividedPowersBot_dpow_eq]

end DividedPowerAlgebra
