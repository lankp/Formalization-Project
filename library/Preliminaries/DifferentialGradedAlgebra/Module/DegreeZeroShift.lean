/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DegreeZeroShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra
public import Preliminaries.DifferentialGradedAlgebra.Module.HasShift

/-!
# Differential graded modules in degree zero and the shift

Let `S` be an algebra over a commutative ring `R` and `A` an `R`-algebra identified with `Sᵐᵒᵖ`. The
functor from the differential graded modules over `S` in degree zero to the complexes of `A`-modules
commutes with the shift, by the identity in each degree.

## Main definitions

* `DifferentialGradedModule.degreeZeroComplexShiftIso`: the isomorphism for a module
* `DifferentialGradedModule.degreeZeroComponentFunctor_commShift`: the compatibility of the functor
  with the shift

## References

* [Stacks Project, Tag 09JL](https://stacks.math.columbia.edu/tag/09JL)
* [Stacks Project, Tag 09JI](https://stacks.math.columbia.edu/tag/09JI)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

open DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {S : Type u} [Ring S] [Algebra R S] [IsOppositeAlgebra R S A]

attribute [local instance] degreeZeroOppositeModule degreeZeroComponentModule

/-- The differential of the complex of homogeneous components is the differential of the
differential graded module. -/
theorem degreeZeroComplex_d_val (M : DifferentialGradedModule (degreeZero R S)) {p q : ℤ}
    (hpq : p + 1 = q) (x : (degreeZeroComplex (A := A) M).X p) :
    (((degreeZeroComplex (A := A) M).d p q).hom x : M.grading q).val =
      M.d (x : M.grading p).val := by
  subst hpq
  exact congrArg (fun g ↦ (g.hom x).1) (degreeZeroComplex_d_self ..)

/-- Transporting a homogeneous component along an equality of degrees does not change the
underlying element. -/
theorem degreeZeroComplex_eqToHom_val (M : DifferentialGradedModule (degreeZero R S)) {i j : ℤ}
    (hij : i = j) (x : M.grading i) :
    ((eqToHom (congrArg (fun m : ℤ ↦ ModuleCat.of A (M.grading m)) hij)) x).val = x.val := by
  subst hij
  rfl

/-- Scalars pulled out of a homogeneous component of the complex of homogeneous components. -/
theorem degreeZeroComplex_zsmul_val (M : DifferentialGradedModule (degreeZero R S)) (p c : ℤ)
    (y : (degreeZeroComplex (A := A) M).X p) :
    (c • y : M.grading p).val = c • (y : M.grading p).val := rfl

/-- A unit of `ℤ` acting on a morphism of modules acts on its values. -/
theorem units_smul_hom_apply {X Y : ModuleCat.{u} A} (u : ℤˣ) (f : X ⟶ Y) (x : X) :
    (u • f).hom x = (u : ℤ) • f.hom x := rfl

/-- The degree-`i` term of the complex of homogeneous components of `M[k]` is the degree-`i` term
of the `k`-th shift of the complex of homogeneous components of `M`. -/
theorem degreeZeroComplex_shift_X_eq (M : DifferentialGradedModule (degreeZero R S)) (k i : ℤ) :
    (degreeZeroComplex (A := A) (shift M k)).X i =
      ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) k).obj
        (degreeZeroComplex (A := A) M)).X i := rfl

/-- The differential of the shifted complex of homogeneous components, read through the unshifted
differential graded module. -/
theorem degreeZeroComplex_shiftCochain_d_val (M : DifferentialGradedModule (degreeZero R S))
    (k i : ℤ) (x : (degreeZeroComplex (A := A) M).X (i + k)) :
    ((k.negOnePow • (degreeZeroComplex (A := A) M).d (i + k) (i + 1 + k)).hom x :
        M.grading (i + 1 + k)).val =
      (k.negOnePow : ℤ) • M.d (x : M.grading (i + k)).val := by
  rw [units_smul_hom_apply, degreeZeroComplex_zsmul_val,
    degreeZeroComplex_d_val (A := A) M (show i + k + 1 = i + 1 + k by lia)]

/-- The differential of the complex of homogeneous components of the shifted differential graded
module, read through the unshifted module. -/
theorem degreeZeroComplex_shiftModule_d_val (M : DifferentialGradedModule (degreeZero R S))
    (k i : ℤ) (y : (degreeZeroComplex (A := A) (shift M k)).X i) :
    (((degreeZeroComplex (A := A) (shift M k)).d i (i + 1)).hom y :
        (shift M k).grading (i + 1)).val =
      (k.negOnePow : ℤ) • M.d (y : (shift M k).grading i).val := by
  exact degreeZeroComplex_d_val (A := A) (shift M k) rfl y

/-- The complex of `A`-modules of `M[k]` is the shift by `k` of the complex of `M`. -/
def degreeZeroComplexShiftIso (M : DifferentialGradedModule (degreeZero R S)) (k : ℤ) :
    degreeZeroComplex (A := A) (shift M k) ≅
      (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) k).obj
        (degreeZeroComplex (A := A) M) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ eqToIso (degreeZeroComplex_shift_X_eq (A := A) M k i)) ?_
  rintro i _ rfl
  exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    (degreeZeroComplex_shiftCochain_d_val (A := A) M k i x).trans
      (degreeZeroComplex_shiftModule_d_val (A := A) M k i x).symm

/-- The comparison of the shift with the homogeneous-components functor, natural in the
differential graded module. -/
def degreeZeroComponentShiftNatIso (k : ℤ) :
    CategoryTheory.shiftFunctor (DifferentialGradedModule (degreeZero R S)) k ⋙
        degreeZeroComponentFunctor R A ≅
      degreeZeroComponentFunctor R A ⋙
        CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) k :=
  NatIso.ofComponents (fun M ↦ degreeZeroComplexShiftIso (A := A) M k) (by
    intro M N f
    ext i x
    rfl)

/-- The functor to complexes of `A`-modules commutes with the shift. -/
instance degreeZeroComponentFunctor_commShift :
    (degreeZeroComponentFunctor R A).CommShift ℤ where
  commShiftIso := degreeZeroComponentShiftNatIso
  commShiftIso_zero := by
    ext M n x
    rw [Functor.CommShift.isoZero_hom_app]
    exact Subtype.ext (degreeZeroComplex_eqToHom_val (A := A) M (add_zero n).symm
      ((shiftZeroHom (degreeZero R S) M).gradedMap n x)).symm
  commShiftIso_add a b := by
    ext M n x
    rw [Functor.CommShift.isoAdd_hom_app]
    exact Subtype.ext (degreeZeroComplex_eqToHom_val (A := A) M
      (show n + b + a = n + (a + b) by lia)
      ((shiftAddHom (degreeZero R S) M a b).gradedMap n x)).symm

end DifferentialGradedModule

end
