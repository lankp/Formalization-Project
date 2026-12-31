/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPGeneral.lean,
StacksFrontier/Algebra/DifferentialGraded/Module/LeftOrthogonalAcyclicGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the direct sums of shifts of the
algebra, in a module of their own; proofs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.DifferentialGradedAlgebra.Module.Homotopy
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModule
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift

/-!
# Direct sums of shifts of a differential graded algebra

A homomorphism from `⨁ᵢ A[kᵢ]` to a differential graded module `M` is given by cocycles `xᵢ` of `M`
of degrees `-kᵢ`. It is null-homotopic if all `xᵢ` are coboundaries.

## Main definitions

* `DifferentialGradedModule.directSumShifts`: the module `⨁ᵢ A[kᵢ]`
* `DifferentialGradedModule.directSumShiftsDesc`: the homomorphism given by cocycles

## Main results

* `DifferentialGradedModule.homotopic_zero_of_directSumShifts`: it is null-homotopic if the cocycles
  are coboundaries
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v w t

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R) {ι : Type t} (k : ι → ℤ)

/-- The direct sum `⨁ᵢ A[kᵢ]` of shifts of the algebra. -/
@[implicit_reducible]
def directSumShifts : DifferentialGradedModule.{u, v, max t v} A :=
  directSumObj fun i ↦ shift (regularModule A) (k i)

variable {A k}

/-- An element of `⨁ᵢ A[kᵢ]` is homogeneous of degree `n` if and only if its components have degrees
`n + kᵢ` in `A`. -/
theorem mem_directSumShifts_grading {n : ℤ} {x : ⨁ _ : ι, A.A} :
    x ∈ (directSumShifts A k).grading n ↔ ∀ i, x i ∈ A.grading (n + k i) := Iff.rfl

variable (k) in
/-- The identity `(⨁ᵢ A[kᵢ])[m] = ⨁ᵢ A[kᵢ + m]`, as a homomorphism. -/
def directSumShiftsShift (m : ℤ) :
    Hom (shift (directSumShifts A k) m) (directSumShifts A fun i ↦ k i + m) where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading n (x : ⨁ _ : ι, A.A) hx i := by
    have h : x i ∈ A.grading (n + m + k i) := hx i
    rwa [show n + m + k i = n + (k i + m) by ring] at h
  map_d := LinearMap.ext fun (x : ⨁ _ : ι, A.A) ↦ DirectSum.ext fun i ↦ by
    change m.negOnePow • (k i).negOnePow • A.d (x i) = (k i + m).negOnePow • A.d (x i)
    rw [Int.negOnePow_add, mul_comm, mul_smul]

variable [DecidableEq ι] {M : DifferentialGradedModule.{u, v, w} A}

/-- A property of the elements of `⨁ᵢ A[kᵢ]` holds if it holds for the elements of the summands and
is additive. -/
@[elab_as_elim]
theorem directSumShifts_induction {p : (directSumShifts A k).M → Prop} (z : (directSumShifts A k).M)
    (zero : p 0)
    (of : ∀ i a, p (DirectSum.of (fun _ : ι ↦ A.A) i a)) (add : ∀ y z, p y → p z → p (y + z)) :
      p z :=
  DirectSum.induction_on z zero of add

/-- The differential of `⨁ᵢ A[kᵢ]` on the `i`-th summand is `(-1)^kᵢ d`. -/
theorem directSumShifts_d_of (i : ι) (a : A.A) :
    (directSumShifts A k).d (DirectSum.of (fun _ : ι ↦ A.A) i a) =
      DirectSum.of (fun _ : ι ↦ A.A) i ((k i).negOnePow • A.d a) :=
  directSumObj_d_of (fun i ↦ shift (regularModule A) (k i)) i a

variable (k) in
/-- The linear map from `⨁ᵢ A[kᵢ]` to a differential graded module that sends the unit of the `i`-th
summand to `x i`. -/
def directSumShiftsEval (x : ι → M.M) : (directSumShifts A k).M →ₗ[MulOpposite A.A] M.M :=
  DirectSum.toModule (MulOpposite A.A) ι M.M fun i ↦ toSpanSingleton (x i)

/-- The value of `directSumShiftsEval k x` on an element of a summand. -/
@[simp] theorem directSumShiftsEval_of (x : ι → M.M) (i : ι) (a : A.A) :
    directSumShiftsEval k x (DirectSum.of (fun _ : ι ↦ A.A) i a) = MulOpposite.op a • x i :=
  DirectSum.toModule_lof (MulOpposite A.A) (φ := fun i ↦ toSpanSingleton (x i)) i a

/-- The linear map that sends the units of all summands to zero vanishes. -/
@[simp] theorem directSumShiftsEval_zero (z : (directSumShifts A k).M) :
    directSumShiftsEval k (fun _ ↦ (0 : M.M)) z = 0 := by
  induction z using directSumShifts_induction with
  | zero => exact map_zero _
  | of i a => rw [directSumShiftsEval_of, smul_zero]
  | add y z hy hz => rw [map_add, hy, hz, add_zero]

/-- If `x i` has degree `p - kᵢ` for all `i`, then `directSumShiftsEval k x` has degree `p`. -/
theorem directSumShiftsEval_mem {p : ℤ} {x : ι → M.M} (hx : ∀ i, x i ∈ M.grading (p - k i)) {n : ℤ}
    {z : (directSumShifts A k).M} (hz : z ∈ (directSumShifts A k).grading n) :
    directSumShiftsEval k x z ∈ M.grading (p + n) := by
  classical
  let z : ⨁ _ : ι, A.A := z
  change directSumShiftsEval k x z ∈ _
  rw [← DirectSum.sum_support_of z, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h := M.smul_mem _ _ _ _ (hx i) (hz i)
  rw [show p - k i + (n + k i) = p + n by ring] at h
  exact (directSumShiftsEval_of x i (z i)).symm ▸ h

/-- The Leibniz rule for `directSumShiftsEval k x`, if `x i` has degree `p - kᵢ` for all `i`. -/
theorem d_directSumShiftsEval {p : ℤ} {x : ι → M.M} (hx : ∀ i, x i ∈ M.grading (p - k i))
    (z : (directSumShifts A k).M) :
    M.d (directSumShiftsEval k x z) = directSumShiftsEval k (fun i ↦ M.d (x i)) z +
      p.negOnePow • directSumShiftsEval k x ((directSumShifts A k).d z) := by
  induction z using directSumShifts_induction with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | of i a =>
    rw [directSumShifts_d_of, directSumShiftsEval_of, directSumShiftsEval_of,
      directSumShiftsEval_of, leibniz_apply M _ _ (hx i), Int.negOnePow_sub, Units.val_mul,
      mul_smul, Units.smul_def (k i).negOnePow, Units.smul_def p.negOnePow, MulOpposite.op_smul,
      smul_assoc]
  | add y z hy hz =>
    simp only [map_add, hy, hz, smul_add]
    abel

/-- A homomorphism from `⨁ᵢ A[kᵢ]` is determined by its values on the units of the summands. -/
theorem Hom.toFun_eq_directSumShiftsEval (f : Hom (directSumShifts A k) M)
    (z : (directSumShifts A k).M) :
    f.toFun z = directSumShiftsEval k (fun i ↦ f.toFun (DirectSum.of (fun _ : ι ↦ A.A) i 1)) z := by
  induction z using directSumShifts_induction with
  | zero => simp only [map_zero]
  | of i a =>
    rw [directSumShiftsEval_of, ← f.map_smul]
    exact congrArg f.toFun ((congrArg _ (one_mul a).symm).trans
      (_root_.map_smul (DirectSum.lof (MulOpposite A.A) ι (fun _ ↦ A.A) i) (MulOpposite.op a) 1))
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The unit of the `i`-th summand of `⨁ᵢ A[kᵢ]` has degree `-kᵢ`. -/
theorem of_one_mem_directSumShifts_grading (i : ι) :
    DirectSum.of (fun _ : ι ↦ A.A) i 1 ∈ (directSumShifts A k).grading (-k i) := by
  refine DirectSum.lof_mem_componentwiseGrading (g := fun i ↦
    (shift (regularModule A) (k i)).grading) i ?_
  rw [shift_grading, neg_add_cancel]
  exact SetLike.one_mem_graded A.grading

/-- The unit of the `i`-th summand of `⨁ᵢ A[kᵢ]` is a cocycle. -/
theorem directSumShifts_d_of_one (i : ι) :
    (directSumShifts A k).d (DirectSum.of (fun _ : ι ↦ A.A) i 1) = 0 := by
  rw [directSumShifts_d_of, A.d_one, smul_zero, map_zero]

/-- The homomorphism from `⨁ᵢ A[kᵢ]` that sends the unit of the `i`-th summand to the cocycle `x i`.
-/
def directSumShiftsDesc (x : ι → M.M) (hx : ∀ i, x i ∈ M.grading (-k i))
    (hdx : ∀ i, M.d (x i) = 0) : Hom (directSumShifts A k) M where
  toFun := (directSumShiftsEval k x).restrictScalars R
  map_smul z a := map_smul (directSumShiftsEval k x) (MulOpposite.op a) z
  map_grading n z hz := by
    have h := directSumShiftsEval_mem (p := 0) (fun i ↦ by simpa only [zero_sub] using hx i) hz
    rwa [zero_add] at h
  map_d := LinearMap.ext fun z ↦ by
    have h := d_directSumShiftsEval (p := 0) (fun i ↦ by simpa only [zero_sub] using hx i) z
    rw [funext hdx, directSumShiftsEval_zero, zero_add, Int.negOnePow_zero, one_smul] at h
    exact h.symm

/-- The value of `directSumShiftsDesc x` on the unit of a summand. -/
@[simp] theorem directSumShiftsDesc_toFun_of_one (x : ι → M.M) (hx : ∀ i, x i ∈ M.grading (-k i))
    (hdx : ∀ i, M.d (x i) = 0) (i : ι) :
    (directSumShiftsDesc x hx hdx).toFun (DirectSum.of (fun _ : ι ↦ A.A) i 1) = x i :=
  (directSumShiftsEval_of x i 1).trans (by rw [MulOpposite.op_one, one_smul])

/-- A homomorphism from `⨁ᵢ A[kᵢ]` that sends the units of the summands to coboundaries is
null-homotopic. -/
theorem homotopic_zero_of_directSumShifts {M : DifferentialGradedModule.{u, v, max t v} A}
    (f : directSumShifts A k ⟶ M)
    (h : ∀ i, ∃ y ∈ M.grading (-k i - 1), M.d y = f.toFun (DirectSum.of (fun _ : ι ↦ A.A) i 1)) :
      Homotopic f 0 := by
  choose y hy hdy using h
  have hy' (i : ι) : y i ∈ M.grading (-1 - k i) := by
    rw [show -1 - k i = -k i - 1 by ring]
    exact hy i
  refine ⟨{ toLinearMap := directSumShiftsEval k y, map_grading := fun n z hz ↦ ?_, homotopy_eq :=
    fun z ↦ ?_ }⟩
  · rw [show n - 1 = -1 + n by ring]
    exact directSumShiftsEval_mem hy' hz
  · rw [d_directSumShiftsEval hy', Int.negOnePow_neg, Int.negOnePow_one,
      f.toFun_eq_directSumShiftsEval, funext hdy]
    simp only [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero, Units.smul_def, Units.val_neg,
      Units.val_one, neg_smul, one_smul, neg_add_cancel_right]

end DifferentialGradedModule
