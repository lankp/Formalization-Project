/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftGradedModuleBimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedModuleLeftRight
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# A left graded module over a commutative graded algebra is a right graded module, and a bimodule

A left graded module over a sheaf of graded algebras `A` has an action `A_i ⊗ M_n ⟶ M_{i + n}`, a
right one an action `M_n ⊗ A_i ⟶ M_{n + i}`. When `A` is commutative the two notions agree: the
right action is the left action with its arguments exchanged. This file is the direction
`library/Preliminaries/ModulesOnSites/Sheaf/GradedModuleLeftRight.lean` does not do — that file
reads a right graded module as a left one — and then puts the two actions together, making a left
graded module over a commutative `A` a graded `(A, A)`-bimodule.

As in that file the transport is pushed into a single auxiliary family
`SheafOfModules.LeftGradedModule.flipSmul`, whose defining equality is stated with the target
degree as a *variable*; each of its computation rules is proved by substituting that variable
away, after which the transport disappears and the rule is the matching field of the left module.
The rules that move a degree are heterogeneous equalities, exactly as the associativity and
unitality fields of a left graded module already are.

The graded relative tensor product takes a right module on the left and a left module on the
right, and carries an action only when the right-hand factor is a bimodule; so the bimodule
structure is what defines the relative tensor product `ℳ ⊗_𝒜 𝒩` of two left graded modules over a
commutative graded algebra, as in property (6) of [Stacks, Tag 01O7].

## Main definitions

* `SheafOfModules.GradedAlgebra.MulComm` is commutativity of the multiplication of a sheaf of
  graded algebras, which `SheafOfModules.GradedAlgebra` does not ask for.

## Main results

* `SheafOfModules.LeftGradedModule.smul_congr`: the left action is a congruence for heterogeneous
  equality of its arguments along equalities of their degrees.

## References

* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
* [Stacks Project, Tag 0FR5](https://stacks.math.columbia.edu/tag/0FR5)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

open CategoryTheory

universe t a m v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

variable {A : GradedAlgebra.{t, a} R}

namespace LeftGradedModule

variable (M : LeftGradedModule.{t, a, m} A)

/-- **The action of a left graded module is a congruence for heterogeneous equality of its
arguments**, along equalities of the degrees they live in. -/
theorem smul_congr {i i' n n' : ℤ} (hi : i = i') (hn : n = n') (U : Cᵒᵖ)
    {α : (A.piece i).val.obj U} {α' : (A.piece i').val.obj U} (hα : HEq α α')
    {x : (M.piece n).val.obj U} {x' : (M.piece n').val.obj U} (hx : HEq x x') :
    HEq (M.smul i n U α x) (M.smul i' n' U α' x') := by
  subst hi
  subst hn
  rw [eq_of_heq hα, eq_of_heq hx]

end LeftGradedModule

end SheafOfModules

end
