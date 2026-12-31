/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/HomBaseChangeOnWedges.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.ExteriorPower.HomBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf

/-!
# Values of the base change of homomorphisms on wedges

The functional on `⋀ⁿ_S(S^ι)` that `exteriorPower.homFreeBaseChangeEquiv` assigns to
`Ψ : ⋀ⁿ_R(R^ι) → S` has the values of `Ψ` on the wedges of vectors of `R^ι`.

## Main results

* `exteriorPower.homFreeBaseChangeEquiv_apply_ιMulti_baseChange`: this statement.
* `exteriorPower.piScalarRight_one_tmul_single`: the base change of a standard basis vector.
* `exteriorPower.homFreeBaseChangeEquiv_apply_ιMulti_single`: the values on standard basis vectors.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open scoped ExteriorAlgebra
open TensorProduct

namespace exteriorPower

variable (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The functional of `Ψ` maps the wedge of the images of `v₁, …, vₙ` in `S^ι` to
`Ψ (v₁ ∧ ⋯ ∧ vₙ)`. -/
theorem homFreeBaseChangeEquiv_apply_ιMulti_baseChange
    (Ψ : (⋀[R]^n (ι → R)) →ₗ[R] S) (v : Fin n → (ι → R)) :
    homFreeBaseChangeEquiv R S ι n Ψ
        (exteriorPower.ιMulti S n fun k ↦
          Algebra.TensorProduct.piScalarRight R S S ι ((1 : S) ⊗ₜ[R] v k)) =
      Ψ (exteriorPower.ιMulti R n v) := by
  have hcongr : (_root_.exteriorPowerCongr n
        (Algebra.TensorProduct.piScalarRight R S S ι).toLinearEquiv).symm
      (exteriorPower.ιMulti S n fun k ↦
        Algebra.TensorProduct.piScalarRight R S S ι ((1 : S) ⊗ₜ[R] v k)) =
      exteriorPower.ιMulti S n fun k ↦ (1 : S) ⊗ₜ[R] v k := by
    simp [LinearEquiv.symm_apply_eq, DCAG.exteriorPowerCongr_ιMulti]
  have hbc : (ExteriorAlgebra.exteriorPowerBaseChange R S (ι → R) n).symm
        (exteriorPower.ιMulti S n fun k ↦ (1 : S) ⊗ₜ[R] v k) =
      (1 : S) ⊗ₜ[R] exteriorPower.ιMulti R n v := by
    rw [LinearEquiv.symm_apply_eq,
      ExteriorAlgebra.exteriorPowerBaseChange_tmul_ιMulti, one_smul]
  rw [homFreeBaseChangeEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply]
  rw [hcongr, hbc]
  exact LinearMap.liftBaseChange_one_tmul (A := S) Ψ (exteriorPower.ιMulti R n v)

/-- The base change of a standard basis vector of `Rⁱ` is the standard basis vector of `Sⁱ`. -/
theorem piScalarRight_one_tmul_single (j : ι) :
    Algebra.TensorProduct.piScalarRight R S S ι ((1 : S) ⊗ₜ[R] Pi.single j (1 : R)) =
      Pi.single j (1 : S) := by
  rw [Algebra.TensorProduct.piScalarRight_tmul]
  funext i
  by_cases h : j = i <;> simp [h]

/-- The base-change identification on a wedge of standard basis vectors. -/
theorem homFreeBaseChangeEquiv_apply_ιMulti_single
    (Ψ : (⋀[R]^n (ι → R)) →ₗ[R] S) (v : Fin n → ι) :
    homFreeBaseChangeEquiv R S ι n Ψ
        (exteriorPower.ιMulti S n fun k ↦ Pi.single (v k) (1 : S)) =
      Ψ (exteriorPower.ιMulti R n fun k ↦ Pi.single (v k) (1 : R)) := by
  refine Eq.trans (congrArg (homFreeBaseChangeEquiv R S ι n Ψ) ?_)
    (homFreeBaseChangeEquiv_apply_ιMulti_baseChange R S ι n Ψ
      (fun k ↦ Pi.single (v k) (1 : R)))
  exact congrArg (exteriorPower.ιMulti S n)
    (funext fun k ↦ (piScalarRight_one_tmul_single R S ι (v k)).symm)

end exteriorPower
