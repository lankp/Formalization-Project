/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Shift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.DirectSumGrading
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic

/-!
# Shifts of differential graded modules

The shift `M[k]` of a right differential graded module `M` has the same underlying right module, the
grading `M[k]^n = M^{n+k}` and the differential `(-1)^k d`. It is a functor of `M`.

## Main definitions

* `DifferentialGradedModule.shift`: the module `M[k]`
* `DifferentialGradedModule.shiftMap`: the shift of a homomorphism
* `DifferentialGradedModule.shiftFunctor`: the shift functor

## References

* [Stacks Project, Tag 09JL](https://stacks.math.columbia.edu/tag/09JL)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

/-- The `k`-shifted differential graded module `M[k]`: degree `n` is the old degree `n + k`,
the differential is multiplied by `(-1)^k`, and the right algebra action is unchanged. -/
@[stacks 09JL "the shifted module", implicit_reducible]
noncomputable def shift (M : DifferentialGradedModule A) (k : ℤ) :
    DifferentialGradedModule A where
  M := M.M
  grading n := M.grading (n + k)
  decomposition := DirectSum.Decomposition.reindex M.grading (Equiv.addRight k)
  smul_mem n m x a hx ha := by
    rw [add_right_comm]
    exact M.smul_mem (n + k) m x a hx ha
  d := k.negOnePow • M.d
  d_comp_d := by
    ext x
    have hd : M.d (M.d x) = 0 := LinearMap.congr_fun M.d_comp_d x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul_unit, hd, smul_zero,
      LinearMap.zero_apply]
  d_mem n x hx := by
    rw [LinearMap.smul_apply, add_right_comm]
    exact zsmul_mem (M.d_mem (n + k) x hx) _
  leibniz n m x a hx ha := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, M.leibniz (n + k) m x a hx ha, smul_add,
      smul_comm k.negOnePow (MulOpposite.op a), ← Units.smul_def, ← Units.smul_def, smul_smul,
      Int.negOnePow_add, mul_left_comm, Int.units_mul_self, mul_one]

/-- The degree-`n` part of `M[k]` is the degree-`n + k` part of `M`. -/
@[simp] theorem shift_grading (M : DifferentialGradedModule A) (k n : ℤ) :
    (shift M k).grading n = M.grading (n + k) := rfl

/-- The differential of `M[k]` is the differential of `M` multiplied by `(-1)^k`. -/
@[simp] theorem shift_d (M : DifferentialGradedModule A) (k : ℤ) :
    (shift M k).d = k.negOnePow • M.d := rfl

/-- A homomorphism of differential graded modules, viewed as a homomorphism of their `k`-shifts
by the same underlying linear map. -/
@[stacks 09JL "the shifted homomorphism"]
def shiftMap {M N : DifferentialGradedModule A} (f : Hom M N) (k : ℤ) :
    Hom (shift M k) (shift N k) where
  toFun := f.toFun
  map_smul := f.map_smul
  map_grading := fun n x hx ↦ f.map_grading (n + k) x hx
  map_d := by
    ext x
    change f.toFun (k.negOnePow • M.d x) = k.negOnePow • N.d (f.toFun x)
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    exact congrArg (fun y ↦ k.negOnePow • y)
      ((LinearMap.congr_fun f.map_d x) : f.toFun (M.d x) = N.d (f.toFun x))

/-- The shift of a homomorphism has the same underlying linear map as the homomorphism. -/
@[simp] theorem shiftMap_toFun {M N : DifferentialGradedModule A} (f : Hom M N) (k : ℤ) :
    (shiftMap f k).toFun = f.toFun := rfl

/-- Shifting by `k`, as a functor on the category of differential graded modules. -/
@[stacks 09JL "the shift functor", implicit_reducible]
noncomputable def shiftFunctor (A : DifferentialGradedAlgebra R) (k : ℤ) :
    DifferentialGradedModule A ⥤ DifferentialGradedModule A where
  obj M := shift M k
  map f := shiftMap f k
  map_id M := by
    change shiftMap (Hom.id M) k = Hom.id (shift M k)
    apply Hom.ext
    rfl
  map_comp f g := by
    change shiftMap (Hom.comp g f) k = Hom.comp (shiftMap g k) (shiftMap f k)
    apply Hom.ext
    rfl

/-- The shift functor by `k` sends a differential graded module `M` to `M[k]`. -/
@[simp] theorem shiftFunctor_obj (A : DifferentialGradedAlgebra R) (k : ℤ)
    (M : DifferentialGradedModule A) : (shiftFunctor A k).obj M = shift M k := rfl

/-- The shift functor by `k` does not change the underlying linear map of a morphism. -/
@[simp] theorem shiftFunctor_map_toFun (A : DifferentialGradedAlgebra R) (k : ℤ)
    {M N : DifferentialGradedModule A} (f : M ⟶ N) :
    ((shiftFunctor A k).map f).toFun = f.toFun := rfl

end DifferentialGradedModule
