/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/EvaluationAtOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.Restriction
public import Preliminaries.Tags.StacksAttribute

/-!
# Evaluation at one for differential graded modules

Let `φ : A → B` be a homomorphism of differential graded algebras over a commutative ring `R`
and let `N` be a right differential graded `B`-module. The graded Hom from the regular module
`B`, viewed as a right differential graded `A`-module, is canonically the restriction of `N`
along `φ`, and the isomorphism is evaluation at the unit `1 ∈ B`; it is compatible with the
differentials and natural in `N`.

## Main definitions

* `DifferentialGradedModule.regularModule`: a differential graded algebra regarded as a right
  differential graded module over itself.

## Implementation notes

The homogeneous Hom modules are those of the differential graded category of differential graded
modules, `DifferentialGradedModule.homogeneousMapSubmodule`, applied to the regular module; the
data bundles the graded Hom together with the degreewise identifications rather than relying on
a total graded Hom module, which the differential graded category does not provide. Bijectivity
of the evaluation morphism is what makes it an isomorphism of differential graded modules.

## References

* [Stacks Project, Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX)
-/

@[expose] public section

namespace DifferentialGradedModule

universe u v

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, v} R}

/-- The regular right differential graded module over a differential graded algebra: the algebra
itself, acting on itself on the right. -/
public abbrev regularModule (B : DifferentialGradedAlgebra.{u, v} R) :
    DifferentialGradedModule.{u, v, v} B where
  M := B.A
  grading := B.grading
  d := B.d
  d_comp_d := B.d_comp_d
  d_mem := B.d_mem
  smul_mem := by
    intro n m x a hx ha
    simpa [MulOpposite.smul_eq_mul_unop] using SetLike.mul_mem_graded hx ha
  leibniz := by
    intro n m x a hx ha
    simpa [MulOpposite.smul_eq_mul_unop] using B.leibniz n m x a hx ha

end DifferentialGradedModule
