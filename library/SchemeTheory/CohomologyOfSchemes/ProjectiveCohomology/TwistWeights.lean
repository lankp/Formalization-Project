/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/TwistWeights.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-!
# Finiteness of the weights of a fixed degree

## Main results

* `DCAG.ProjectiveCohomology.finite_nonneg_weights`: there are finitely many vectors in `ℤⁿ⁺¹` with
  sum `d` and entries `≥ 0`.
* `DCAG.ProjectiveCohomology.finite_neg_weights`: there are finitely many vectors in `ℤⁿ⁺¹` with sum
  `d` and entries `< 0`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public section

namespace DCAG.ProjectiveCohomology

/-! ### The two extreme weight ranges are finite -/

section Finiteness

variable {n : ℕ}

/-- There are finitely many vectors in `ℤⁿ⁺¹` with entries in `[lo, hi]`. -/
theorem finite_setOf_forall_mem_Icc (lo hi : ℤ) :
    {e : Fin (n + 1) → ℤ | ∀ i, e i ∈ Set.Icc lo hi}.Finite :=
  Set.Finite.subset (Set.Finite.pi fun _ : Fin (n + 1) => Set.finite_Icc lo hi)
    fun _ he i _ => he i

/-- There are finitely many vectors in `ℤⁿ⁺¹` with sum `d` and entries `≥ 0`. -/
theorem finite_nonneg_weights (d : ℤ) :
    {e : Fin (n + 1) → ℤ | (∑ i, e i) = d ∧ ∀ i, 0 ≤ e i}.Finite := by
  refine Set.Finite.subset (finite_setOf_forall_mem_Icc (n := n) 0 d) ?_
  rintro e ⟨hsum, hnn⟩ i
  refine ⟨hnn i, ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (f := e) (fun j _ => hnn j) (Finset.mem_univ i)

/-- There are finitely many vectors in `ℤⁿ⁺¹` with sum `d` and entries `< 0`. -/
theorem finite_neg_weights (d : ℤ) :
    {e : Fin (n + 1) → ℤ | (∑ i, e i) = d ∧ ∀ i, e i < 0}.Finite := by
  refine Set.Finite.subset (finite_setOf_forall_mem_Icc (n := n) d (-1)) ?_
  rintro e ⟨hsum, hneg⟩ i
  have hi := hneg i
  refine ⟨?_, by lia⟩
  have hle : -(e i) ≤ ∑ j, -(e j) :=
    Finset.single_le_sum (f := fun j => -(e j)) (fun j _ => neg_nonneg.2 (hneg j).le)
      (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib, hsum] at hle
  lia

end Finiteness

end DCAG.ProjectiveCohomology

end
