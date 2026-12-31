/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorNatTransCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.DerivedCategories.LeftDerivedNatTransCommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorBimoduleMap
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated

/-!
# The transformation `1 ⊗ f` commutes with the shift

A homomorphism `f : N ⟶ N'` of differential graded `(A, B)`-bimodules gives a natural transformation
`1 ⊗ f : - ⊗_A^𝐋 N ⟶ - ⊗_A^𝐋 N'`. It commutes with the shift, and so do the transformations on
differential graded modules and on homotopy categories.

## Main results

* `DifferentialGraded.Bimodule.tensorModuleNatTrans_commShift`: on differential graded modules
* `DifferentialGraded.Bimodule.tensorHomotopyNatTrans_commShift`: on homotopy categories
* `DifferentialGraded.Bimodule.derivedTensorNatTrans_commShift`: on derived categories

## References

* [Stacks Project, Tag 09S3](https://stacks.math.columbia.edu/tag/09S3)
* [Stacks Project, Tag 0FQN](https://stacks.math.columbia.edu/tag/0FQN)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- The isomorphism `M[n] ⊗_A N ≅ (M ⊗_A N)[n]` of the functor `- ⊗_A N` is the inverse of
`tensorShiftIso`. -/
theorem commShiftIso_tensorCompFunctor_hom_app (N : Bimodule A B) (n : ℤ)
    (M : DifferentialGradedModule.{u, u, u} A) :
    ((tensorCompFunctor N).commShiftIso n).hom.app M = (tensorShiftIso N M n).inv := rfl

/-- The transformation `1 ⊗ f` on differential graded modules commutes with the shift. -/
instance tensorModuleNatTrans_commShift {N N' : Bimodule A B} (f : N ⟶ N') :
    NatTrans.CommShift (tensorModuleNatTrans f) ℤ := by
  refine ⟨fun n ↦ ?_⟩
  ext M
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  refine tensorObj_hom_ext N (DifferentialGradedModule.shift M n) _ _ fun x y ↦ ?_
  have hL : (((tensorCompFunctor N).commShiftIso n).hom.app M).toFun
        (((tensorDGFunctor N).pure (DifferentialGradedModule.shift M n)).toLinearMap x y) =
      ((tensorDGFunctor N).pure M).toLinearMap x y :=
    tensorShiftIso_inv_pure N M n x y
  have hR : (((tensorCompFunctor N').commShiftIso n).hom.app M).toFun
        (((tensorDGFunctor N').pure (DifferentialGradedModule.shift M n)).toLinearMap x
          (f.rightHom.toFun y)) =
      ((tensorDGFunctor N').pure M).toLinearMap x (f.rightHom.toFun y) :=
    tensorShiftIso_inv_pure N' M n x (f.rightHom.toFun y)
  have eL : ((CategoryTheory.shiftFunctor (DifferentialGradedModule B) n).map
        ((tensorModuleNatTrans f).app M)).toFun
        ((((tensorCompFunctor N).commShiftIso n).hom.app M).toFun
          (((tensorDGFunctor N).pure (DifferentialGradedModule.shift M n)).toLinearMap x y)) =
      ((tensorDGFunctor N').pure M).toLinearMap x (f.rightHom.toFun y) := by
    rw [hL]
    exact tensorHomOfBimoduleHom_pure f M x y
  have eR : (((tensorCompFunctor N').commShiftIso n).hom.app M).toFun
        (((tensorModuleNatTrans f).app (DifferentialGradedModule.shift M n)).toFun
          (((tensorDGFunctor N).pure (DifferentialGradedModule.shift M n)).toLinearMap x y)) =
      ((tensorDGFunctor N').pure M).toLinearMap x (f.rightHom.toFun y) := by
    rw [show ((tensorModuleNatTrans f).app (DifferentialGradedModule.shift M n)).toFun
          (((tensorDGFunctor N).pure (DifferentialGradedModule.shift M n)).toLinearMap x y) =
        ((tensorDGFunctor N').pure (DifferentialGradedModule.shift M n)).toLinearMap x
          (f.rightHom.toFun y) from tensorHomOfBimoduleHom_pure f _ x y]
    exact hR
  exact eL.trans eR.symm

/-- The transformation `1 ⊗ f` on homotopy categories commutes with the shift. -/
instance tensorHomotopyNatTrans_commShift {N N' : Bimodule A B} (f : N ⟶ N') :
    NatTrans.CommShift (tensorHomotopyNatTrans f) ℤ := by
  have hw : Functor.whiskerLeft (toHomotopyCategory A) (tensorHomotopyNatTrans f) =
      (tensorCompFunctorQuotientIso N).inv ≫
        Functor.whiskerRight (tensorModuleNatTrans f) (toHomotopyCategory B) ≫
          (tensorCompFunctorQuotientIso N').hom :=
    NatTrans.ext (funext fun M ↦ tensorHomotopyNatTrans_app f M)
  have h : NatTrans.CommShift
      (Functor.whiskerLeft (toHomotopyCategory A) (tensorHomotopyNatTrans f)) ℤ := by
    rw [hw]; infer_instance
  exact NatTrans.commShift_of_whiskerLeft (toHomotopyCategory A) (tensorHomotopyNatTrans f) h

/-- The transformation `1 ⊗ f` of functors `K(A, d) ⥤ D(B, d)` commutes with the shift. -/
instance ordinaryTensorNatTrans_commShift {N N' : Bimodule A B} (f : N ⟶ N') :
    NatTrans.CommShift (ordinaryTensorNatTrans f) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight (tensorHomotopyNatTrans f) (quasiIsomorphisms B).Q) ℤ)

/-- The transformation `1 ⊗ f` of derived tensor products commutes with the shift. -/
instance derivedTensorNatTrans_commShift {N N' : Bimodule A B} (f : N ⟶ N') :
    NatTrans.CommShift (derivedTensorNatTrans f) ℤ :=
  Functor.leftDerivedNatTrans_commShift (derivedTensorFunctor N) (derivedTensorFunctor N')
    (derivedTensorFunctorCounit N) (derivedTensorFunctorCounit N') (quasiIsomorphisms A) ℤ
    (ordinaryTensorNatTrans f)

end DifferentialGraded.Bimodule

end
