/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreGlue/Minor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreGlue.Overlap
public import SchemeTheory.ConstructionsOfSchemes.SegreProjection.Substitution

/-!
# The minor relation, and the overlaps of the standard charts of the Segre product

In the Segre product

`(x_i y_j) · (x_{i'} y_k) = (x_i y_k) · (x_{i'} y_j)`,

so that the standard opens of the two products are equal, and all four generators are invertible on
them.

## Main results

* `DCAG.AlgebraicGeometry.SegreGlue.genSub_mul_genSub_comm`: In the Segre product, `(x_i y_j)(x_{i'}
  y_k) = (x_i y_k)(x_{i'} y_j)`.
* `DCAG.AlgebraicGeometry.SegreGlue.inf_basicOpen_genSub_le_swapLeft` and
  `DCAG.AlgebraicGeometry.SegreGlue.inf_basicOpen_genSub_le_swapRight`: on the overlap of the charts
  at `(i, j)` and `(i', k)`, the generators `x_i y_k` and `x_{i'} y_j` are invertible.
* `DCAG.AlgebraicGeometry.SegreGlue.crossComm_substLeftGraded` and
  `DCAG.AlgebraicGeometry.SegreGlue.crossComm_substRightGraded`: the substitutions satisfy
  `DCAG.AlgebraicGeometry.SegreGlue.CrossComm`.
* `DCAG.AlgebraicGeometry.SegreGlue.inf_basicOpen_genSub_le_substLeft`: The overlap lies in the open
  where the substitution at `y_j` is defined at `x_i x_{i'}`.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open DCAG.RingTheory.SegreProduct DCAG.RingTheory.SegreProjection
open DCAG.AlgebraicGeometry.SegreProjection

namespace DCAG.AlgebraicGeometry.SegreGlue

universe u v

variable (R : Type u) [CommRing R] (X Y : Type v)

/-! ### Homogeneous elements of degree one and two -/

/-- A variable is homogeneous of degree one. -/
theorem X_mem (i : X) :
    (MvPolynomial.X i : MvPolynomial X R) ∈ MvPolynomial.homogeneousSubmodule X R 1 :=
  MvPolynomial.isHomogeneous_X R i

/-- A product of two variables is homogeneous of degree two. -/
theorem X_mul_X_mem (i i' : X) :
    (MvPolynomial.X i * MvPolynomial.X i' : MvPolynomial X R) ∈
      MvPolynomial.homogeneousSubmodule X R 2 :=
  (MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R i')

/-! ### The minor relation -/

/-- In the Segre product, `(x_i y_j)(x_{i'} y_k) = (x_i y_k)(x_{i'} y_j)`. -/
theorem genSub_mul_genSub_comm (i i' : X) (j k : Y) :
    SegreCharts.genSub R X Y (i, j) * SegreCharts.genSub R X Y (i', k) =
      SegreCharts.genSub R X Y (i, k) * SegreCharts.genSub R X Y (i', j) := by
  apply Subtype.ext
  have hmul : ∀ a b : segre R X Y,
      ((a * b : segre R X Y) : MvPolynomial (X ⊕ Y) R) = (a : MvPolynomial (X ⊕ Y) R) * b :=
    fun _ _ ↦ rfl
  rw [hmul, hmul]
  change gen R X Y (i, j) * gen R X Y (i', k) = gen R X Y (i, k) * gen R X Y (i', j)
  simp only [gen_eq]
  ring

/-! ### The substitutions cross-commute -/

/-- The substitutions at two variables of the second group cross-commute. -/
theorem crossComm_substLeftGraded (j k : Y) :
    CrossComm (MvPolynomial.homogeneousSubmodule X R) (grading R X Y)
      (substLeftGraded R X Y j) (substLeftGraded R X Y k) :=
  fun _ _ _ ha hb ↦ substLeft_mul_comm R X Y j k
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ha)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hb)

/-- The analogue of `DCAG.AlgebraicGeometry.SegreGlue.crossComm_substLeftGraded` for the other
factor. -/
theorem crossComm_substRightGraded (i i' : X) :
    CrossComm (MvPolynomial.homogeneousSubmodule Y R) (grading R X Y)
      (substRightGraded R X Y i) (substRightGraded R X Y i') :=
  fun _ _ _ ha hb ↦ substRight_mul_comm R X Y i i'
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ha)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hb)

/-! ### The substitutions at a product of two variables -/

/-- The substitution at `y_j` sends the product `x_i x_{i'}` to the product
`(x_i y_j) (x_{i'} y_j)` of two generators of the Segre product. -/
theorem substLeftGraded_X_mul_X (j : Y) (i i' : X) :
    substLeftGraded R X Y j (MvPolynomial.X i * MvPolynomial.X i') =
      SegreCharts.genSub R X Y (i, j) * SegreCharts.genSub R X Y (i', j) := by
  rw [map_mul, substLeftGraded_X, substLeftGraded_X]

/-- The substitution at `x_i` sends the product `y_j y_k` to the product
`(x_i y_j) (x_i y_k)` of two generators of the Segre product. -/
theorem substRightGraded_X_mul_X (i : X) (j k : Y) :
    substRightGraded R X Y i (MvPolynomial.X j * MvPolynomial.X k) =
      SegreCharts.genSub R X Y (i, j) * SegreCharts.genSub R X Y (i, k) := by
  rw [map_mul, substRightGraded_X, substRightGraded_X]

/-! ### The overlap of two standard charts -/

section Overlaps

variable [GradedAlgebra (grading R X Y)] (i i' : X) (j k : Y)

/-- On the overlap of the charts at `(i, j)` and at `(i', k)` the generator `x_i y_k` is invertible.
-/
theorem inf_basicOpen_genSub_le_swapLeft :
    AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) ⊓
        AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', k)) ≤
      AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, k)) := by
  rw [← AlgebraicGeometry.Proj.basicOpen_mul, genSub_mul_genSub_comm,
    AlgebraicGeometry.Proj.basicOpen_mul]
  exact inf_le_left

/-- On the overlap of the charts at `(i, j)` and at `(i', k)` the generator `x_{i'} y_j` is
invertible. -/
theorem inf_basicOpen_genSub_le_swapRight :
    AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) ⊓
        AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', k)) ≤
      AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', j)) := by
  rw [← AlgebraicGeometry.Proj.basicOpen_mul, genSub_mul_genSub_comm,
    AlgebraicGeometry.Proj.basicOpen_mul]
  exact inf_le_right

/-- The overlap lies in the open where the substitution at `y_j` is defined at `x_i x_{i'}`. -/
theorem inf_basicOpen_genSub_le_substLeft :
    AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) ⊓
        AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', k)) ≤
      AlgebraicGeometry.Proj.basicOpen (grading R X Y)
      (substLeftGraded R X Y j (MvPolynomial.X i * MvPolynomial.X i')) := by
  rw [substLeftGraded_X_mul_X, AlgebraicGeometry.Proj.basicOpen_mul]
  exact le_inf inf_le_left (inf_basicOpen_genSub_le_swapRight R X Y i i' j k)

/-- The overlap lies in the open where the substitution at `y_k` is defined at `x_i x_{i'}`. -/
theorem inf_basicOpen_genSub_le_substLeft' :
    AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) ⊓
        AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', k)) ≤
      AlgebraicGeometry.Proj.basicOpen (grading R X Y)
      (substLeftGraded R X Y k (MvPolynomial.X i * MvPolynomial.X i')) := by
  rw [substLeftGraded_X_mul_X, AlgebraicGeometry.Proj.basicOpen_mul]
  exact le_inf (inf_basicOpen_genSub_le_swapLeft R X Y i i' j k) inf_le_right

/-- The overlap lies in the open where the substitution at `x_i` is defined at `y_j y_k`. -/
theorem inf_basicOpen_genSub_le_substRight :
    AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) ⊓
        AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', k)) ≤
      AlgebraicGeometry.Proj.basicOpen (grading R X Y)
      (substRightGraded R X Y i (MvPolynomial.X j * MvPolynomial.X k)) := by
  rw [substRightGraded_X_mul_X, AlgebraicGeometry.Proj.basicOpen_mul]
  exact le_inf inf_le_left (inf_basicOpen_genSub_le_swapLeft R X Y i i' j k)

/-- The overlap lies in the open where the substitution at `x_{i'}` is defined at `y_j y_k`. -/
theorem inf_basicOpen_genSub_le_substRight' :
    AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i, j)) ⊓
        AlgebraicGeometry.Proj.basicOpen (grading R X Y) (SegreCharts.genSub R X Y (i', k)) ≤
      AlgebraicGeometry.Proj.basicOpen (grading R X Y)
      (substRightGraded R X Y i' (MvPolynomial.X j * MvPolynomial.X k)) := by
  rw [substRightGraded_X_mul_X, AlgebraicGeometry.Proj.basicOpen_mul]
  exact le_inf (inf_basicOpen_genSub_le_swapRight R X Y i i' j k) inf_le_right

end Overlaps

end DCAG.AlgebraicGeometry.SegreGlue
