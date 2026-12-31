/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/Matrix/MaximalMinors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Determinants of updated rows

## Main results

* `det_updateRow_linear`: the determinant is linear in each row, written as a sum over the entries
  of the row.
-/

@[expose] public section

open Matrix

variable {R : Type*} [CommRing R] {n m : ℕ}

-- ===== merged from DCAG.Ch10.Sec15.Tag080R =====

open Matrix

variable {R : Type*} [CommRing R] {m₀ n : ℕ}

/-- Determinant of a row-update of a sum over a finset distributes as a sum. -/
theorem det_updateRow_finset_sum {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) (s : Finset (Fin m))
    (w : Fin m → (Fin m → R)) :
    (A.updateRow j (∑ k ∈ s, w k)).det = ∑ k ∈ s, (A.updateRow j (w k)).det := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have : (0 : Fin m → R) = (0 : R) • (0 : Fin m → R) := by simp
    rw [this, Matrix.det_updateRow_smul, zero_mul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ih]

/-- Linearity of the determinant in the `j`-th row, expanded over single-entry
rows. -/
theorem det_updateRow_linear {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) (v : Fin m → R) :
    (A.updateRow j v).det = ∑ k, v k * (A.updateRow j (Pi.single k 1)).det := by
  have hv : v = ∑ k, (fun k ↦ v k • (Pi.single k 1 : Fin m → R)) k := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      rw [ite_eq_right (by simpa [eq_comm] using hb), mul_zero]
    · simp
  conv_lhs => rw [hv]
  rw [det_updateRow_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.det_updateRow_smul]

-- Main Statement(s)
