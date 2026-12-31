/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DirectSum/ParityOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# The parity operator of an integer grading

## Main definitions

* `DirectSum.gradedProjection`: the projection of a graded module onto the part of degree `i`.
* `DirectSum.parity`: the endomorphism that is multiplication by `(-1)^n` in degree `n`.

## Main results

* `DirectSum.linearMap_ext_of_mem`: linear maps that agree on homogeneous elements are equal.
-/

@[expose] public noncomputable section

universe u w

namespace DirectSum

variable {R : Type u} [Ring R] {M : Type w} [AddCommGroup M] [Module R M]

/-- Two linear maps out of a graded module that agree on homogeneous elements are equal. -/
theorem linearMap_ext_of_mem {ι : Type*} [DecidableEq ι] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] {N : Type*} [AddCommGroup N] [Module R N]
    {f g : M →ₗ[R] N} (h : ∀ (i : ι) (x : M), x ∈ ℳ i → f x = g x) : f = g := by
  classical
  ext x
  have hsum : (∑ i ∈ DFinsupp.support (DirectSum.decompose ℳ x),
      ((DirectSum.decompose ℳ x) i : M)) = x :=
    DirectSum.sum_support_decompose ℳ x
  rw [← hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i _ ((DirectSum.decompose ℳ x) i).2

section Projection

variable {ι : Type*} [DecidableEq ι] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The projection of a graded module onto the part of degree `i`, as an endomorphism. -/
def gradedProjection (i : ι) : M →ₗ[R] M :=
  (ℳ i).subtype ∘ₗ (DirectSum.component R ι (fun j ↦ ℳ j) i) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

/-- The projection is the component of degree `i`. -/
theorem gradedProjection_apply (i : ι) (x : M) :
    gradedProjection ℳ i x = (DirectSum.decompose ℳ x i : M) := rfl

/-- The projection has values in the part of degree `i`. -/
theorem gradedProjection_mem (i : ι) (x : M) : gradedProjection ℳ i x ∈ ℳ i :=
  (DirectSum.decompose ℳ x i).2

/-- The projection fixes the elements of degree `i`. -/
theorem gradedProjection_of_mem_same {i : ι} {x : M} (hx : x ∈ ℳ i) :
    gradedProjection ℳ i x = x := by
  rw [gradedProjection_apply, DirectSum.decompose_of_mem_same ℳ hx]

/-- The projection vanishes on the elements of other degrees. -/
theorem gradedProjection_of_mem_ne {i j : ι} {x : M} (hx : x ∈ ℳ j) (hij : j ≠ i) :
    gradedProjection ℳ i x = 0 := by
  rw [gradedProjection_apply, DirectSum.decompose_of_mem_ne ℳ hx hij]

end Projection

variable (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The parity operator of an integer grading: multiplication by `(-1)^n` in degree `n`. -/
def parity : M →ₗ[R] M :=
  (DirectSum.toModule R ℤ M
      (fun n ↦ ((n.negOnePow : ℤ) • ((ℳ n).subtype : ℳ n →ₗ[R] M))))
    ∘ₗ (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

/-- The parity operator multiplies a homogeneous element of degree `n` by `(-1)^n`. -/
theorem parity_apply_of_mem {n : ℤ} {x : M} (hx : x ∈ ℳ n) :
    parity ℳ x = (n.negOnePow : ℤ) • x := by
  classical
  rw [parity, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℳ hx]
  rw [show (DirectSum.of (fun i ↦ ℳ i) n ⟨x, hx⟩)
      = DirectSum.lof R ℤ (fun i ↦ ℳ i) n ⟨x, hx⟩ from rfl]
  simp [DirectSum.toModule_lof]

/-- The parity operator preserves the grading. -/
theorem parity_mem {n : ℤ} {x : M} (hx : x ∈ ℳ n) : parity ℳ x ∈ ℳ n := by
  rw [parity_apply_of_mem ℳ hx]
  exact zsmul_mem hx _

end DirectSum
