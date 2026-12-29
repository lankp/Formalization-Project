/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/Bimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.Basic
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategory

/-!
# Differential graded bimodule structures and endomorphisms

Let `A` and `B` be differential graded algebras over a commutative ring `R` and let `M` be a right
differential graded `B`-module. A left differential graded action of `A` on the complex underlying
`M` makes `M` a differential graded `(A, B)`-bimodule exactly when every homogeneous left
multiplication is right `B`-linear. Such actions correspond to homomorphisms of differential graded
algebras from `A` into the right `B`-linear endomorphisms of `M`.

## Main definitions

* `DifferentialGradedModule.IsRightLinearCochain`: a homogeneous cochain of the underlying complex
  is induced by a homogeneous morphism of right `B`-modules.
* `DifferentialGradedModule.BimoduleStructure`: a compatible left action on a fixed right module.

## Implementation notes

The right-linear endomorphism differential graded algebra is represented here by its inclusion in
the endomorphism algebra of the underlying complex: a homomorphism into that subalgebra is a
homomorphism into the full endomorphism algebra each of whose homogeneous images is right
`B`-linear, and right `B`-linearity is expressed through the homogeneous morphisms of the
differential graded category of right `B`-modules. A left action on the underlying complex is the
equivalent action-on-pieces presentation of a left differential graded module.

## References

* [Stacks Project, Tag 0FQI](https://stacks.math.columbia.edu/tag/0FQI)
-/

@[expose] public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]
variable (A : DifferentialGradedAlgebra R) (B : DifferentialGradedAlgebra R)
variable (M : DifferentialGradedModule B)

/-- A homogeneous cochain of the complex underlying `M` is right `B`-linear if it is induced by a
homogeneous morphism of right `B`-modules. -/
def IsRightLinearCochain {n : ℤ} (f : Cochain M.toCochainComplex M.toCochainComplex n) : Prop :=
  ∃ g : HomogeneousMap B M M n,
    ∀ (p : ℤ) (x : M.grading p),
      ((show M.grading (p + n) from f.v p (p + n) rfl x) : M.M) = g.1 x

/-- A differential graded `(A, B)`-bimodule structure compatible with the fixed right differential
graded `B`-module `M`: a left differential graded action of `A` on the underlying complex all of
whose homogeneous multiplications are right `B`-linear. -/
def BimoduleStructure : Type u :=
  { L : A.LeftAction M.toCochainComplex //
    ∀ (n : ℤ) (a : A.grading n), IsRightLinearCochain B M (L.action n a) }

end DifferentialGradedModule
