/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleLeftRight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule

/-!
# Right graded modules over a commutative graded algebra as left modules

## References

* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public section

open CategoryTheory

universe t a m v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A : GradedAlgebra.{t, a} R}

namespace GradedModule

variable (M : GradedModule.{t, a, m} A)

/-- The action `(α, x) ↦ x α` of a right graded module, with values in degree `k = n + i`. -/
def flipSmul {i n k : ℤ} (hk : n + i = k) (U : Cᵒᵖ) :
    (A.piece i).val.obj U →+ (M.piece n).val.obj U →+ (M.piece k).val.obj U :=
  hk ▸ (M.smul n i U).flip

/-- `flipSmul` is the right action. -/
theorem flipSmul_heq {i n k : ℤ} (hk : n + i = k) (U : Cᵒᵖ) (α : (A.piece i).val.obj U)
    (x : (M.piece n).val.obj U) : HEq (M.flipSmul hk U α x) (M.smul n i U x α) := by
  subst hk
  exact HEq.rfl

/-- `flipSmul` is linear in `α`. -/
theorem flipSmul_smul_left {i n k : ℤ} (hk : n + i = k) (U : Cᵒᵖ) (r : R.obj.obj U)
    (α : (A.piece i).val.obj U) (x : (M.piece n).val.obj U) :
    M.flipSmul hk U (r • α) x = r • M.flipSmul hk U α x := by
  subst hk
  exact M.smul_smul_right n i U r x α

/-- `flipSmul` is linear in `x`. -/
theorem flipSmul_smul_right {i n k : ℤ} (hk : n + i = k) (U : Cᵒᵖ) (r : R.obj.obj U)
    (α : (A.piece i).val.obj U) (x : (M.piece n).val.obj U) :
    M.flipSmul hk U α (r • x) = r • M.flipSmul hk U α x := by
  subst hk
  exact M.smul_smul_left n i U r x α

/-- `flipSmul` commutes with restriction. -/
theorem flipSmul_naturality {i n k : ℤ} (hk : n + i = k) {U V : Cᵒᵖ} (f : U ⟶ V)
    (α : (A.piece i).val.obj U) (x : (M.piece n).val.obj U) :
    (M.piece k).val.map f (M.flipSmul hk U α x)
      = M.flipSmul hk V ((A.piece i).val.map f α) ((M.piece n).val.map f x) := by
  subst hk
  exact M.smul_naturality n i f x α

/-- The action respects equalities of the degrees. -/
theorem smul_congr {n n' i i' : ℤ} (hn : n = n') (hi : i = i') (U : Cᵒᵖ)
    {x : (M.piece n).val.obj U} {x' : (M.piece n').val.obj U} (hx : HEq x x')
    {α : (A.piece i).val.obj U} {α' : (A.piece i').val.obj U} (hα : HEq α α') :
    HEq (M.smul n i U x α) (M.smul n' i' U x' α') := by
  subst hn
  subst hi
  rw [eq_of_heq hx, eq_of_heq hα]

/-- A right graded module over a commutative sheaf of graded algebras as a left graded module. -/
def toLeftGradedModule
    (hcomm : ∀ (i j : ℤ) (U : Cᵒᵖ) (α : (A.piece i).val.obj U) (β : (A.piece j).val.obj U),
      HEq ((A.mul i j).app U α β) ((A.mul j i).app U β α)) :
    LeftGradedModule.{t, a, m} A where
  piece := M.piece
  smul i n U := M.flipSmul (add_comm n i) U
  smul_smul_left _ _ U r α x := M.flipSmul_smul_left _ U r α x
  smul_smul_right _ _ U r α x := M.flipSmul_smul_right _ U r α x
  smul_naturality _ _ _ _ f α x := M.flipSmul_naturality _ f α x
  mul_smul i j n U α β x :=
    (M.flipSmul_heq _ U _ x).trans
      ((M.smul_congr rfl (add_comm i j) U HEq.rfl (hcomm i j U α β)).trans
        ((M.smul_mul n j i U x β α).symm.trans
          ((M.smul_congr (add_comm n j) rfl U (M.flipSmul_heq _ U β x).symm HEq.rfl).trans
            (M.flipSmul_heq _ U α _).symm)))
  one_smul n U x := (M.flipSmul_heq _ U _ x).trans (M.smul_one n U x)

/-- The left graded module of `M` has the parts of `M`. -/
@[simp]
theorem toLeftGradedModule_piece
    (hcomm : ∀ (i j : ℤ) (U : Cᵒᵖ) (α : (A.piece i).val.obj U) (β : (A.piece j).val.obj U),
      HEq ((A.mul i j).app U α β) ((A.mul j i).app U β α)) (n : ℤ) :
    (toLeftGradedModule M hcomm).piece n = M.piece n := rfl

end GradedModule

end SheafOfModules
