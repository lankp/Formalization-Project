/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/ExteriorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Contraction on exterior powers and the Koszul complex of a presheaf of abelian groups

A linear form `d : M →ₗ[R] R` contracts the exterior algebra of `M`, and the contraction
carries `⋀^{n+1} M` into `⋀^n M`.  The resulting maps square to zero, so a presheaf `F` of
abelian groups together with a map `ε` to the constant presheaf `ℤ` gives a chain complex
whose term in degree `n` is the objectwise exterior power `⋀^{n+1} F`, the Koszul complex of
`ε`, augmented by `ε` towards the constant presheaf `ℤ`.

## Main definitions

* `exteriorPower.contract` is the contraction `⋀^{n+1} M →ₗ[R] ⋀^n M` by a linear form, the
  restriction of `CliffordAlgebra.contractLeft` to exterior powers.
* `AddCommGrpCat.presheafExteriorPower` is the objectwise exterior power over `ℤ` of a
  presheaf of abelian groups, and `AddCommGrpCat.presheafExteriorPowerOne` identifies the
  first one with the presheaf itself.
* `AddCommGrpCat.presheafKoszulDiff` is the objectwise contraction by a map to the constant
  presheaf `ℤ`, `AddCommGrpCat.presheafKoszul` the chain complex it forms, whose term in
  degree `n` is the `(n+1)`-st exterior power, and
  `AddCommGrpCat.presheafKoszulAugmentation` the map from its term in degree `0` to the
  constant presheaf `ℤ`.

## Main results

* `exteriorPower.contract_contract`: the contraction squares to zero.
-/

@[expose] public noncomputable section

open CategoryTheory CliffordAlgebra ExteriorAlgebra

universe w v u

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Contraction by a linear form carries the `(n+1)`-st exterior power into the `n`-th. -/
theorem contractLeft_mem (d : Module.Dual R M) (n : ℕ) :
    ⋀[R]^(n + 1) M ≤ (⋀[R]^n M).comap (contractLeft d) := by
  set P := LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M) with hP
  induction n with
  | zero =>
      change P ^ 1 ≤ _
      rw [pow_one]
      rintro x ⟨a, rfl⟩
      simp only [Submodule.mem_comap, contractLeft_ι]
      change _ ∈ P ^ 0
      rw [pow_zero]
      exact Submodule.mem_one.2 ⟨d a, rfl⟩
  | succ n ih =>
      change P ^ (n + 1 + 1) ≤ _
      rw [pow_succ' P (n + 1), Submodule.mul_le]
      rintro x ⟨a, rfl⟩ y hy
      simp only [Submodule.mem_comap, contractLeft_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) ?_
      change _ ∈ P ^ (n + 1)
      rw [pow_succ' P n]
      exact Submodule.mul_mem_mul ⟨a, rfl⟩ (ih hy)

/-- Contraction of the `(n+1)`-st exterior power of `M` by a linear form on `M`. -/
@[sga "7 XII 1.3.1"]
def contract (d : Module.Dual R M) (n : ℕ) : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  (contractLeft d).restrict (contractLeft_mem d n)

/-- Contraction on exterior powers is computed by contraction on the exterior algebra. -/
@[simp]
theorem coe_contract (d : Module.Dual R M) (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    (contract d n x : ExteriorAlgebra R M) = contractLeft d (x : ExteriorAlgebra R M) :=
  rfl

/-- Contracting twice by the same linear form gives zero. -/
theorem contract_contract (d : Module.Dual R M) (n : ℕ) (x : ⋀[R]^(n + 1 + 1) M) :
    contract d n (contract d (n + 1) x) = 0 :=
  Subtype.ext (by simp [contractLeft_contractLeft])

/-- Contraction of a product of `n + 1` vectors in the exterior algebra is the alternating
sum of the products with one factor removed, weighted by the value of the linear form at the
removed factor. -/
theorem contractLeft_ιMulti (d : Module.Dual R M) (n : ℕ) (m : Fin (n + 1) → M) :
    contractLeft d (ExteriorAlgebra.ιMulti R (n + 1) m) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * d (m i)) •
        ExteriorAlgebra.ιMulti R n (m ∘ i.succAbove) := by
  induction n with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
      have hcomp : ∀ i : Fin (n + 1),
          ExteriorAlgebra.ιMulti R (n + 1) (m ∘ i.succ.succAbove) =
            CliffordAlgebra.ι (0 : QuadraticForm R M) (m 0) *
              ExteriorAlgebra.ιMulti R n (Matrix.vecTail m ∘ i.succAbove) := by
        intro i
        rw [ExteriorAlgebra.ιMulti_succ_apply]
        congr 1
        exact congrArg _ (funext fun j => by
          simp [Matrix.vecTail, Fin.succ_succAbove_succ])
      have h0 : m ∘ (0 : Fin (n + 2)).succAbove = Matrix.vecTail m := by
        funext j
        simp [Matrix.vecTail]
      rw [ExteriorAlgebra.ιMulti_succ_apply, contractLeft_ι_mul, ih (Matrix.vecTail m)]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [Finset.mul_sum, h0]
      have hstep : ∀ i : Fin (n + 1),
          CliffordAlgebra.ι (0 : QuadraticForm R M) (m 0) *
              (((-1 : R) ^ (i : ℕ) * d (Matrix.vecTail m i)) •
                ExteriorAlgebra.ιMulti R n (Matrix.vecTail m ∘ i.succAbove)) =
            -(((-1 : R) ^ ((i.succ : Fin (n + 2)) : ℕ) * d (m i.succ)) •
                ExteriorAlgebra.ιMulti R (n + 1) (m ∘ i.succ.succAbove)) := by
        intro i
        rw [mul_smul_comm, hcomp i, Fin.val_succ, pow_succ]
        simp [Matrix.vecTail, mul_comm, neg_smul]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hstep i),
        Finset.sum_neg_distrib, sub_neg_eq_add]
      simp

end exteriorPower

end
