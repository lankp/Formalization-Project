/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedRelativeTensorUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.CategoryTheory.GradedObject

/-!
# A sheaf of graded algebras as a module over itself

Let `A` be a sheaf of graded algebras on a site. The multiplication makes `A` a right graded
`A`-module.

## Main definitions

* `SheafOfModules.GradedModule.regularModule`: `A` as a right graded `A`-module

## References

* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

open scoped TensorProduct

universe t m v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedModule

/-- A sheaf of graded algebras as a right graded module over itself. -/
@[stacks 0FQZ "a sheaf of graded algebras as a right graded module over itself"]
def regularModule (A : GradedAlgebra.{t, m} R) : GradedModule.{t, m, m} A where
  piece := A.piece
  smul n i U := (A.mul n i).app U
  smul_smul_left n i U r x y := (A.mul n i).map_smul_left U r x y
  smul_smul_right n i U r x y := (A.mul n i).map_smul_right U r x y
  smul_naturality n i _U _V f x y := (A.mul n i).naturality f x y
  smul_mul n i j U x y z := A.mul_assoc n i j U x y z
  smul_one n U x := A.mul_one n U x

/-- The piece of degree `n` of the regular module of `A` is the piece of degree `n` of `A`. -/
@[simp]
theorem regularModule_piece (A : GradedAlgebra.{t, m} R) (n : ℤ) :
    (regularModule A).piece n = A.piece n := rfl

/-- The action of the regular module of `A` is the multiplication of `A`. -/
@[simp]
theorem regularModule_smul (A : GradedAlgebra.{t, m} R) (n i : ℤ) (U : Cᵒᵖ) :
    (regularModule A).smul n i U = (A.mul n i).app U := rfl

end GradedModule

end SheafOfModules
