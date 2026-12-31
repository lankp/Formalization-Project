/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/TotalExtDimensionOverAField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Finite sums of cardinals

## Main results

* `Cardinal.sum_lt_aleph0_of_finite_support`: a sum of cardinals is finite when every summand is
  finite and only finitely many summands are nonzero.
-/

public section

universe v

/-- A sum of cardinals with finitely many nonzero summands, each of them finite, is finite. -/
theorem Cardinal.sum_lt_aleph0_of_finite_support {ι : Type*} {f : ι → Cardinal.{v}}
    (hsupp : {i | f i ≠ 0}.Finite) (hf : ∀ i, f i < Cardinal.aleph0) :
    Cardinal.sum f < Cardinal.aleph0 := by
  have hmk : Cardinal.sum f = Cardinal.mk (Σ i, (f i).out) := rfl
  have hne : ∀ i, (f i).out → f i ≠ 0 := fun i x h0 ↦
    (Cardinal.mk_eq_zero_iff.1 (by rw [Cardinal.mk_out]; exact h0)).elim x
  have : Finite {i // f i ≠ 0} := Set.Finite.to_subtype hsupp
  have : ∀ i, Finite (f i).out := fun i ↦
    Cardinal.lt_aleph0_iff_finite.1 (by rw [Cardinal.mk_out]; exact hf i)
  rw [hmk, Cardinal.lt_aleph0_iff_finite]
  exact Finite.of_equiv _
    (Equiv.sigmaSubtypeEquivOfSubset (fun i ↦ (f i).out) (fun i ↦ f i ≠ 0) hne)
