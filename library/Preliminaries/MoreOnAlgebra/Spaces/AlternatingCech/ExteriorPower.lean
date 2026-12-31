/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/ExteriorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Contraction on exterior powers

Let `M` be a module over a commutative ring `R`. The contraction by a linear form `d` on the
exterior algebra of `M` takes `⋀^{n+1} M` to `⋀^n M`, and its square is zero.

## Main definitions

* `exteriorPower.contract`: the contraction `⋀^{n+1} M → ⋀^n M`.

## Main results

* `exteriorPower.contract_contract`: the square of the contraction is zero.
* `exteriorPower.contractLeft_ιMulti`: the contraction of a product of vectors as an alternating
  sum.
-/

@[expose] public noncomputable section

open CliffordAlgebra ExteriorAlgebra

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The contraction by a linear form takes `⋀^{n+1} M` to `⋀^n M`. -/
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

/-- The contraction `⋀^{n+1} M → ⋀^n M` by a linear form on `M`. -/
@[sga "7 XII 1.3.1"]
def contract (d : Module.Dual R M) (n : ℕ) : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  (contractLeft d).restrict (contractLeft_mem d n)

/-- The contraction on exterior powers is the restriction of that on the exterior algebra. -/
@[simp]
theorem coe_contract (d : Module.Dual R M) (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    (contract d n x : ExteriorAlgebra R M) = contractLeft d (x : ExteriorAlgebra R M) :=
  rfl

/-- The square of the contraction by a linear form is zero. -/
theorem contract_contract (d : Module.Dual R M) (n : ℕ) (x : ⋀[R]^(n + 1 + 1) M) :
    contract d n (contract d (n + 1) x) = 0 :=
  Subtype.ext (by simp [contractLeft_contractLeft])

/-- The contraction of `m₀ ∧ ⋯ ∧ m_n` by `d` is `∑ᵢ (-1)ⁱ d(mᵢ) m₀ ∧ ⋯ ∧ m̂ᵢ ∧ ⋯ ∧ m_n`. -/
theorem contractLeft_ιMulti (d : Module.Dual R M) (n : ℕ) (m : Fin (n + 1) → M) :
    contractLeft d (ExteriorAlgebra.ιMulti R (n + 1) m) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * d (m i)) •
        ExteriorAlgebra.ιMulti R n (m ∘ i.succAbove) := by
  induction n with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    have hcomp (i : Fin (n + 1)) : ExteriorAlgebra.ιMulti R (n + 1) (m ∘ i.succ.succAbove) =
        CliffordAlgebra.ι (0 : QuadraticForm R M) (m 0) *
          ExteriorAlgebra.ιMulti R n (Matrix.vecTail m ∘ i.succAbove) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      exact congrArg (_ * ExteriorAlgebra.ιMulti R n ·) (funext fun j ↦ by
        simp [Matrix.vecTail, Fin.succ_succAbove_succ])
    have h0 : m ∘ (0 : Fin (n + 2)).succAbove = Matrix.vecTail m := by
      funext j
      simp [Matrix.vecTail]
    rw [ExteriorAlgebra.ιMulti_succ_apply, contractLeft_ι_mul, ih (Matrix.vecTail m),
      Finset.mul_sum, Fin.sum_univ_succ (n := n + 1), h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [mul_smul_comm, hcomp i, Fin.val_succ, pow_succ]
    simp [Matrix.vecTail, neg_smul]

end exteriorPower
