/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/LeftOrthogonalClosedBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.LeftOrthogonalAcyclicGeneral

/-! # Modules with a basis of closed homogeneous elements are orthogonal to the acyclic modules

Let `(A, d)` be a differential graded algebra over a commutative ring `R` and let `M` be a right
differential graded `A`-module. Suppose `M` has a *basis of closed homogeneous elements*: a family
`(e j)` of elements, `e j` homogeneous of degree `k j` and killed by the differential, such that
every element of `M` is uniquely a finite sum `∑ e j · a j` with `a j ∈ A`, and such that
`∑ e j · a j` is homogeneous of degree `n` only when every `a j` is homogeneous of degree
`n - k j`. Then `M`
is a direct sum of shifts of the regular module, and so lies in the left orthogonal of the
acyclic objects of the homotopy category (Tag 09K1 summand by summand).

This is the form in which the modules of sections of a free differential graded module over a
sheaf of differential graded algebras are recognized: their bases are the generators, which are
closed by construction, and no isomorphism with a bundled direct sum of shifts has to be written
down.

## Main definitions

* `DifferentialGradedModule.rightMulMap`: right multiplication by a fixed element, as a right
  `A`-linear map out of the algebra.

## Implementation notes

The proof is `DifferentialGradedModule.General.isNullHomotopic_of_directSum` applied to the
presentation of `M` as `⨁ j, A[-k j]` given by the basis map, each summand contributing a
null-homotopy by `DifferentialGradedModule.General.isNullHomotopic_of_acyclic`. The summand
`A[-k j]` maps to `M` by `a ↦ e j · a`; that this commutes with the differentials is the Leibniz
rule together with `d (e j) = 0`, the sign `(-1)^{-k j}` of the shift being the sign `(-1)^{k j}`
the Leibniz rule produces.

## References

* [Stacks Project, Tag 09K1](https://stacks.math.columbia.edu/tag/09K1)
* [Stacks Project, Tag 09KM](https://stacks.math.columbia.edu/tag/09KM)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace DifferentialGradedModule

universe u v w w'

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- Right multiplication by a fixed element of a right differential graded module, as a map of
right `A`-modules out of the algebra. -/
def rightMulMap {N : DifferentialGradedModule.{u, v, w} A} (y : N.M) :
    A.A →ₗ[MulOpposite A.A] N.M where
  toFun a := MulOpposite.op a • y
  map_add' a b := by rw [MulOpposite.op_add, add_smul]
  map_smul' c a := by
    change MulOpposite.op (a * c.unop) • y = c • (MulOpposite.op a • y)
    rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]

/-- The map `rightMulMap y` sends `a` to `y · a`. -/
@[simp] theorem rightMulMap_apply {N : DifferentialGradedModule.{u, v, w} A} (y : N.M)
    (a : A.A) : rightMulMap y a = MulOpposite.op a • y := rfl

/-- Right multiplication by a fixed element of a right differential graded module, as an
`R`-linear map out of the algebra. -/
def rightMulLinear {N : DifferentialGradedModule.{u, v, w} A} (y : N.M) : A.A →ₗ[R] N.M where
  toFun a := MulOpposite.op a • y
  map_add' a b := by rw [MulOpposite.op_add, add_smul]
  map_smul' r a := by
    change MulOpposite.op (r • a) • y = r • (MulOpposite.op a • y)
    rw [MulOpposite.op_smul, smul_assoc]

/-- The map `rightMulLinear y` sends `a` to `y · a`. -/
@[simp] theorem rightMulLinear_apply {N : DifferentialGradedModule.{u, v, w} A} (y : N.M)
    (a : A.A) : rightMulLinear y a = MulOpposite.op a • y := rfl

end DifferentialGradedModule

end
