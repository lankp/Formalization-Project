/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/EvaluationAtOne.lean,
StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the regular module and
multiplication by an element; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex

/-!
# The regular module of a differential graded algebra

A differential graded algebra is a differential graded module over itself. An element `x` of a
differential graded module `M` gives the map `a ↦ x a` from the algebra to `M`.

## Main definitions

* `DifferentialGradedModule.regularModule`: the algebra as a module over itself
* `DifferentialGradedModule.toSpanSingleton`: the map `a ↦ x a`
-/

@[expose] public section

universe u v w

variable {R : Type u} [CommRing R]

/-- The regular module of a differential graded algebra: the algebra, acting on itself on the right.
An abbreviation, since its elements are used as elements of the algebra. -/
abbrev DifferentialGradedModule.regularModule (B : DifferentialGradedAlgebra.{u, v} R) :
    DifferentialGradedModule.{u, v, v} B where
  M := B.A
  grading := B.grading
  d := B.d
  d_comp_d := B.d_comp_d
  d_mem := B.d_mem
  smul_mem n m x a hx ha := by
    simpa [MulOpposite.smul_eq_mul_unop] using SetLike.mul_mem_graded hx ha
  leibniz n m x a hx ha := by
    simpa [MulOpposite.smul_eq_mul_unop] using B.leibniz n m x a hx ha

/-- The map `a ↦ x a` from a differential graded algebra to a differential graded module, for an
element `x` of the module. -/
def DifferentialGradedModule.toSpanSingleton {A : DifferentialGradedAlgebra.{u, v} R}
    {M : DifferentialGradedModule.{u, v, w} A}
    (x : M.M) : A.A →ₗ[MulOpposite A.A] M.M where
  toFun a := MulOpposite.op a • x
  map_add' a b := by rw [MulOpposite.op_add, add_smul]
  map_smul' c a := by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, MulOpposite.op_unop, mul_smul,
      RingHom.id_apply]

/-- The value of the map `a ↦ x a`. -/
@[simp] theorem DifferentialGradedModule.toSpanSingleton_apply
    {A : DifferentialGradedAlgebra.{u, v} R} {M : DifferentialGradedModule.{u, v, w} A} (x : M.M)
    (a : A.A) : toSpanSingleton x a = MulOpposite.op a • x := rfl
