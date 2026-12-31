/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/HomBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange

/-!
# Homomorphisms from an exterior power of a free module to an algebra

## Main definitions

* `exteriorPower.homFreeBaseChangeEquiv`: for an `R`-algebra `S` and a finite type `ι`, the
  isomorphism `Hom_R(⋀ⁿ_R(R^ι), S) ≃ Hom_S(⋀ⁿ_S(S^ι), S)`.

The right side is a dual, so that `exteriorPower.pairingDual` applies.  The result is an isomorphism
`⋀ⁿ_S(Hom_S(S^ι, S)) ≃ Hom_R(⋀ⁿ_R(R^ι), S)`.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open scoped ExteriorAlgebra

namespace exteriorPower

variable (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The `R`-linear maps `⋀ⁿ_R(Rⁱ) ⟶ S` are the `S`-linear functionals on `⋀ⁿ_S(Sⁱ)`. -/
def homFreeBaseChangeEquiv :
    ((⋀[R]^n (ι → R)) →ₗ[R] S) ≃ₗ[S] Module.Dual S (⋀[S]^n (ι → S)) :=
  LinearMap.liftBaseChangeEquiv S ≪≫ₗ
    LinearEquiv.arrowCongr
      (ExteriorAlgebra.exteriorPowerBaseChange R S (ι → R) n) (LinearEquiv.refl S S) ≪≫ₗ
    LinearEquiv.arrowCongr
      (exteriorPowerCongr n (Algebra.TensorProduct.piScalarRight R S S ι).toLinearEquiv)
      (LinearEquiv.refl S S)

end exteriorPower
