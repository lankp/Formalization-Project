/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftGradedModuleShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.ModulesOnSites.Sheaf.LeftGradedModuleBimodule

/-!
# The shift of a left graded module

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

open CategoryTheory

universe t a m v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A : GradedAlgebra.{t, a} R}

namespace LeftGradedModule

variable (N : LeftGradedModule.{t, a, m} A)

/-- The action respects equalities of degrees of the module. -/
theorem smul_castHom_right {i n n' : ℤ} (h : n = n') (U : Cᵒᵖ) (a : (A.piece i).val.obj U)
    (x : (N.piece n).val.obj U) :
    N.smul i n' U a (castHom N.piece h U x)
      = castHom N.piece (by rw [h]) U (N.smul i n U a x) := by
  subst h
  rfl

/-- The shift `N(k)`: its degree-`n` piece is the degree-`(n + k)` piece of `N`. -/
@[implicit_reducible]
def shift (k : ℤ) : LeftGradedModule.{t, a, m} A where
  piece n := N.piece (n + k)
  smul i n U :=
    AddMonoidHom.mk'
      (fun a ↦ (castHom N.piece (by lia : i + (n + k) = i + n + k) U).comp
        (N.smul i (n + k) U a))
      (fun a b ↦ AddMonoidHom.ext fun x ↦ by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add])
  smul_smul_left i n U r a x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, N.smul_smul_left, castHom_smul]
  smul_smul_right i n U r a x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, N.smul_smul_right, castHom_smul]
  smul_naturality i n {U V} f a x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, castHom_naturality,
      N.smul_naturality]
    rfl
  mul_smul i j n U a b x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    refine ((heq_castHom _ _ _ _).trans ?_).trans (heq_castHom _ _ _ _).symm
    refine (N.mul_smul i j (n + k) U a b x).trans ?_
    exact N.smul_congr rfl (by lia) U HEq.rfl (heq_castHom N.piece _ U _).symm
  one_smul n U x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    exact (heq_castHom _ _ _ _).trans (N.one_smul (n + k) U x)

/-- The degree-`n` piece of `N(k)` is the degree-`(n + k)` piece of `N`. -/
@[simp] theorem shift_piece (k n : ℤ) : (N.shift k).piece n = N.piece (n + k) := rfl

/-- The action on `N(k)` is that on `N`. -/
theorem shift_smul (k i n : ℤ) (U : Cᵒᵖ) (a : (A.piece i).val.obj U)
    (x : (N.piece (n + k)).val.obj U) :
    (N.shift k).smul i n U a x
      = castHom N.piece (by lia : i + (n + k) = i + n + k) U (N.smul i (n + k) U a x) := rfl

/-- Equalities of degrees in `N(k)` are those in `N`. -/
theorem castHom_shift_piece (k : ℤ) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (x : (N.piece (i + k)).val.obj U) :
    castHom (N.shift k).piece h U x = castHom N.piece (by rw [h] : i + k = j + k) U x := by
  subst h
  rfl

/-- `N(k)(l)` is `N(k + l)`. -/
def shiftShiftIso (k l : ℤ) : (N.shift k).shift l ≅ N.shift (k + l) where
  hom :=
    { app n := degCastHom N.piece (by lia : n + l + k = n + (k + l))
      map_smul i n U a x := by
        simp only [degCastHom_val_app, shift_smul, castHom_shift_piece, castHom_castHom,
          smul_castHom_right] }
  inv :=
    { app n := degCastHom N.piece (by lia : n + (k + l) = n + l + k)
      map_smul i n U a x := by
        simp only [degCastHom_val_app, shift_smul, castHom_shift_piece, castHom_castHom,
          smul_castHom_right] }
  hom_inv_id := Hom.ext fun _ ↦
    (degCastHom_comp_degCastHom N.piece _ _).trans (degCastHom_rfl N.piece _)
  inv_hom_id := Hom.ext fun _ ↦
    (degCastHom_comp_degCastHom N.piece _ _).trans (degCastHom_rfl N.piece _)

end LeftGradedModule

end SheafOfModules
