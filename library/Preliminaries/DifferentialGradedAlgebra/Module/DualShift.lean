/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DualShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyI
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift

/-!
# Shifts of products of shifts of the dual

`(⨁ᵢ A[jᵢ + e])^∨ ≅ ((⨁ᵢ A[jᵢ])^∨)[-e]`, and hence `∏ᵢ A^∨[kᵢ + c] ≅ (∏ᵢ A^∨[kᵢ])[c]`.

## Main definitions

* `DifferentialGraded.LeftModule.dualShiftTransport`: the point of one graded dual carrying the
  same character as a given point of the other.
* `DifferentialGraded.LeftModule.dualDirectSumShiftsIso`: the isomorphism
  `(⨁ᵢ A[jᵢ + e])^∨ ≅ ((⨁ᵢ A[jᵢ])^∨)[-e]`.
* `DifferentialGradedModule.productDualShiftsShiftIso`: the isomorphism
  `∏ᵢ A^∨[kᵢ + c] ≅ (∏ᵢ A^∨[kᵢ])[c]`.

## References

* [Stacks Project, Tag 0FQD](https://stacks.math.columbia.edu/tag/0FQD), the graded dual and the
  modules `A^∨[k]`.
* [Stacks Project, Tag 09JL](https://stacks.math.columbia.edu/tag/09JL), the shift.
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped DirectSum

universe u

namespace Int

/-- `(-1)^e · (-1)^{n+e} = (-1)^n`: the two copies of `e` contribute an even amount. -/
theorem negOnePow_mul_negOnePow_add (n e : ℤ) :
    e.negOnePow * (n + e).negOnePow = n.negOnePow := by
  rw [← Int.negOnePow_add, show e + (n + e) = n + 2 * e from by ring, Int.negOnePow_add,
    Int.negOnePow_two_mul, mul_one]

end Int

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

/-- A `ℤ`-multiple of a point of the graded dual, read on underlying characters. -/
theorem dualChar_zsmul {M : LeftModule A} (c : ℤ) (x : (dual M).M) :
    dualChar (c • x) = c • dualChar x := rfl

/-- The differential of a shift of the graded dual, read on underlying characters: the dual
differential multiplied by the sign of the shift. -/
theorem dualChar_shift_d {M : LeftModule A} (c : ℤ)
    (x : (DifferentialGradedModule.shift (dual M) c).M) :
    dualChar ((DifferentialGradedModule.shift (dual M) c).d x)
      = (c.negOnePow : ℤ) • dualD0 M (dualChar x) := by
  rw [show (DifferentialGradedModule.shift (dual M) c).d x = (c.negOnePow : ℤ) • (dual M).d x
    from rfl, dualChar_zsmul, dualChar_d]

/-- Homogeneity in a shift of the graded dual is support of the underlying character in a single
degree, shifted. -/
theorem mem_shift_dual_grading {M : LeftModule A} {c n : ℤ}
    {x : (DifferentialGradedModule.shift (dual M) c).M} :
    x ∈ (DifferentialGradedModule.shift (dual M) c).grading n ↔
      dualChar x ∈ dualPiece M (n + c) := mem_dual_grading

/-! ### Reindexing the shifts of `⨁ᵢ A[jᵢ]` -/

variable {ι : Type u} {j j' : ι → ℤ} {e : ℤ}

/-- If `jᵢ' = jᵢ + e` for all `i`, then `(⨁ᵢ A[jᵢ'])^n = (⨁ᵢ A[jᵢ])^{n+e}`. -/
theorem directSumShifts_grading_congr (hj : ∀ i, j' i = j i + e) (n : ℤ) :
    (directSumShifts A j').grading n = (directSumShifts A j).grading (n + e) := by
  refine Submodule.ext fun x ↦ ?_
  rw [mem_directSumShifts_grading, mem_directSumShifts_grading]
  refine forall_congr' fun i ↦ ?_
  rw [hj i, show n + (j i + e) = n + e + j i from by ring]

/-- The reindexed hypothesis, read from the other side: `jᵢ = jᵢ' + (-e)`. -/
theorem directSumShifts_congr_symm (hj : ∀ i, j' i = j i + e) : ∀ i, j i = j' i + -e :=
  fun i ↦ by rw [hj i]; ring

/-- The differential of `⨁ᵢ A[jᵢ]` does not depend on the shifts. -/
theorem directSumShifts_d_congr (x : (directSumShifts A j').M) :
    (directSumShifts A j').d x = (directSumShifts A j).d x := rfl

/-- If `jᵢ' = jᵢ + e` for all `i`, the parity operators of `⨁ᵢ A[jᵢ']` and `⨁ᵢ A[jᵢ]` differ by
`(-1)^e`. -/
theorem parity_directSumShifts_congr (hj : ∀ i, j' i = j i + e)
    (x : (directSumShifts A j').M) :
    DirectSum.parity (directSumShifts A j').grading x
      = (e.negOnePow : ℤ) • DirectSum.parity (directSumShifts A j).grading x := by
  refine induction_homogeneous (M := directSumShifts A j')
    (p := fun y ↦ DirectSum.parity (directSumShifts A j').grading y
      = (e.negOnePow : ℤ) • DirectSum.parity (directSumShifts A j).grading y) x
    (fun n y hy ↦ ?_) (by simp) (fun y z hy hz ↦ by
      simp only [map_add, hy, hz, smul_add])
  have hy' : y ∈ (directSumShifts A j).grading (n + e) := by
    rw [← directSumShifts_grading_congr hj]; exact hy
  rw [DirectSum.parity_apply_of_mem _ hy, DirectSum.parity_apply_of_mem _ hy', smul_smul,
    ← Units.val_mul, Int.negOnePow_mul_negOnePow_add]

/-- If `jᵢ' = jᵢ + e` for all `i`, the signed differentials of `⨁ᵢ A[jᵢ']` and `⨁ᵢ A[jᵢ]` differ by
`(-1)^e`. -/
theorem signedDifferential_directSumShifts_congr (hj : ∀ i, j' i = j i + e)
    (x : (directSumShifts A j').M) :
    signedDifferential (directSumShifts A j') x
      = (e.negOnePow : ℤ) • signedDifferential (directSumShifts A j) x := by
  rw [signedDifferential, signedDifferential, LinearMap.comp_apply, LinearMap.comp_apply,
    parity_directSumShifts_congr hj, map_zsmul, directSumShifts_d_congr (j' := j') (j := j)]

/-- If `jᵢ' = jᵢ + e` for all `i`, the characters of `⨁ᵢ A[jᵢ']` of degree `n` are those of
`⨁ᵢ A[jᵢ]` of degree `n - e`. -/
theorem dualPiece_directSumShifts_congr (hj : ∀ i, j' i = j i + e) (n : ℤ) :
    dualPiece (directSumShifts A j') n = dualPiece (directSumShifts A j) (n - e) := by
  refine Submodule.ext fun l ↦ ?_
  rw [mem_dualPiece, mem_dualPiece]
  constructor
  · intro h m hm x hx
    refine h (m - e) (by lia) x ?_
    rwa [directSumShifts_grading_congr hj, show m - e + e = m by ring]
  · intro h m hm x hx
    rw [directSumShifts_grading_congr hj] at hx
    exact h (m + e) (by lia) x hx

/-- The characters supported in single degrees of `⨁ᵢ A[jᵢ']` are sums of such for `⨁ᵢ A[jᵢ]`. -/
private theorem dualCarrier_directSumShifts_le (hj : ∀ i, j' i = j i + e) :
    dualCarrier (directSumShifts A j') ≤ dualCarrier (directSumShifts A j) :=
  iSup_le fun n ↦ le_iSup_of_le (n - e) (dualPiece_directSumShifts_congr hj n).le

/-- The dual of `⨁ᵢ A[jᵢ]` as a set of characters does not change if all `jᵢ` change by the same
number. -/
theorem dualCarrier_directSumShifts_congr (hj : ∀ i, j' i = j i + e) :
    dualCarrier (directSumShifts A j') = dualCarrier (directSumShifts A j) :=
  le_antisymm (dualCarrier_directSumShifts_le hj)
    (dualCarrier_directSumShifts_le (directSumShifts_congr_symm hj))

/-- If `jᵢ' = jᵢ + e` for all `i`, the differentials of the duals differ by `(-1)^e`. -/
theorem dualD0_directSumShifts_congr (hj : ∀ i, j' i = j i + e)
    (l : CharacterModule (directSumShifts A j').M) :
    dualD0 (directSumShifts A j') l = (e.negOnePow : ℤ) • dualD0 (directSumShifts A j) l := by
  ext y
  simp only [dualD0_apply, zsmul_char_apply, signedDifferential_directSumShifts_congr hj,
    map_zsmul]

/-! ### The comparison isomorphism -/

/-- The element of `(⨁ᵢ A[jᵢ])^∨` with the same character as an element of `(⨁ᵢ A[jᵢ'])^∨`. -/
def dualShiftTransport (hj : ∀ i, j' i = j i + e) (x : (dual (directSumShifts A j')).M) :
    (dual (directSumShifts A j)).M :=
  dualOf (M := directSumShifts A j) (dualChar (M := directSumShifts A j') x)
    (by rw [← dualCarrier_directSumShifts_congr hj]
        exact dualChar_mem (M := directSumShifts A j') x)

/-- The transport does not change the underlying character. -/
@[simp] theorem dualChar_dualShiftTransport (hj : ∀ i, j' i = j i + e)
    (x : (dual (directSumShifts A j')).M) :
    dualChar (M := directSumShifts A j) (dualShiftTransport hj x)
      = dualChar (M := directSumShifts A j') x := dualChar_dualOf _ _

/-- The transport, as an `R`-linear map. -/
def dualShiftTransportLinear (hj : ∀ i, j' i = j i + e) :
    (dual (directSumShifts A j')).M →ₗ[R] (dual (directSumShifts A j)).M where
  toFun := dualShiftTransport hj
  map_add' x y := dualChar_injective (M := directSumShifts A j) (by
    rw [dualChar_dualShiftTransport, dualChar_add (M := directSumShifts A j),
      dualChar_dualShiftTransport, dualChar_dualShiftTransport,
      dualChar_add (M := directSumShifts A j') x y])
  map_smul' r x := dualChar_injective (M := directSumShifts A j) (by
    rw [dualChar_dualShiftTransport, dualChar_smul (M := directSumShifts A j),
      dualChar_dualShiftTransport, dualChar_smul (M := directSumShifts A j') r x]
    rfl)

/-- The transport, read as a linear map, is the transport. -/
@[simp] theorem dualShiftTransportLinear_apply (hj : ∀ i, j' i = j i + e)
    (x : (dual (directSumShifts A j')).M) :
    dualShiftTransportLinear hj x = dualShiftTransport hj x := rfl

/-- The homomorphism `(⨁ᵢ A[jᵢ + e])^∨ ⟶ ((⨁ᵢ A[jᵢ])^∨)[-e]` that is the identity on characters. -/
def dualShiftTransportHom (hj : ∀ i, j' i = j i + e) :
    dual (directSumShifts A j') ⟶ DifferentialGradedModule.shift (dual (directSumShifts A j))
      (-e) where
  toFun := dualShiftTransportLinear hj
  map_smul x a := dualChar_injective (M := directSumShifts A j) (by
    rw [dualShiftTransportLinear_apply, dualChar_dualShiftTransport,
      dualChar_op_smul (M := directSumShifts A j') a x,
      dualChar_op_smul (M := directSumShifts A j) a (dualShiftTransportLinear hj x),
      dualShiftTransportLinear_apply, dualChar_dualShiftTransport]
    rfl)
  map_grading n x hx := by
    refine mem_shift_dual_grading.mpr ?_
    rw [dualShiftTransportLinear_apply, dualChar_dualShiftTransport,
      show n + -e = n - e from by ring, ← dualPiece_directSumShifts_congr hj]
    exact mem_dual_grading.mp hx
  map_d := by
    refine LinearMap.ext fun x ↦ dualChar_injective (M := directSumShifts A j) ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dualShiftTransportLinear_apply,
      dualChar_dualShiftTransport, dualChar_d, dualD0_directSumShifts_congr hj,
      dualChar_shift_d, dualShiftTransportLinear_apply, dualChar_dualShiftTransport,
      Int.negOnePow_neg]

/-- The homomorphism `((⨁ᵢ A[jᵢ])^∨)[-e] ⟶ (⨁ᵢ A[jᵢ + e])^∨` that is the identity on characters. -/
def dualShiftTransportInvHom (hj : ∀ i, j' i = j i + e) :
    DifferentialGradedModule.shift (dual (directSumShifts A j)) (-e) ⟶
      dual (directSumShifts A j') where
  toFun := dualShiftTransportLinear (directSumShifts_congr_symm hj)
  map_smul x a := dualChar_injective (M := directSumShifts A j') (by
    rw [dualShiftTransportLinear_apply, dualChar_dualShiftTransport,
      dualChar_op_smul (M := directSumShifts A j) a x,
      dualChar_op_smul (M := directSumShifts A j') a
        (dualShiftTransportLinear (directSumShifts_congr_symm hj) x),
      dualShiftTransportLinear_apply, dualChar_dualShiftTransport]
    rfl)
  map_grading n x hx := by
    refine mem_dual_grading.mpr ?_
    rw [dualShiftTransportLinear_apply, dualChar_dualShiftTransport,
      dualPiece_directSumShifts_congr hj, show n - e = n + -e from by ring]
    exact mem_shift_dual_grading.mp hx
  map_d := by
    refine LinearMap.ext fun x ↦ dualChar_injective (M := directSumShifts A j') ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dualShiftTransportLinear_apply,
      dualChar_dualShiftTransport, dualChar_shift_d, dualChar_d,
      dualD0_directSumShifts_congr hj, dualShiftTransportLinear_apply,
      dualChar_dualShiftTransport, Int.negOnePow_neg]

/-- The isomorphism `(⨁ᵢ A[jᵢ + e])^∨ ≅ ((⨁ᵢ A[jᵢ])^∨)[-e]`. -/
def dualDirectSumShiftsIso (hj : ∀ i, j' i = j i + e) :
    dual (directSumShifts A j') ≅
      DifferentialGradedModule.shift (dual (directSumShifts A j)) (-e) where
  hom := dualShiftTransportHom hj
  inv := dualShiftTransportInvHom hj
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    dualChar_injective (M := directSumShifts A j') (by
      rw [DifferentialGradedModule.Hom.comp_toFun_apply]
      exact (dualChar_dualShiftTransport (directSumShifts_congr_symm hj)
          (dualShiftTransport hj x)).trans (dualChar_dualShiftTransport hj x)))
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    dualChar_injective (M := directSumShifts A j) (by
      rw [DifferentialGradedModule.Hom.comp_toFun_apply]
      exact (dualChar_dualShiftTransport hj
          (dualShiftTransport (directSumShifts_congr_symm hj) x)).trans
        (dualChar_dualShiftTransport (directSumShifts_congr_symm hj) x)))

end DifferentialGraded.LeftModule

namespace DifferentialGradedModule

open DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R]

/-- The isomorphism `∏ᵢ A^∨[kᵢ + c] ≅ (∏ᵢ A^∨[kᵢ])[c]`. -/
def productDualShiftsShiftIso (A : DifferentialGradedAlgebra R) {ι : Type u}
    (k : ι → ℤ) (c : ℤ) :
    productDualShifts A (fun i ↦ k i + c) ≅ shift (productDualShifts A k) c :=
  dualDirectSumShiftsIso (A := A) (j := fun i ↦ -k i) (j' := fun i ↦ -(k i + c)) (e := -c)
      (fun _ ↦ by ring) ≪≫
    eqToIso (congrArg (shift (productDualShifts A k)) (neg_neg c))

end DifferentialGradedModule

end
