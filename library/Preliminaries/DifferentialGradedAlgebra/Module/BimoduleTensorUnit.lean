/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCohomology

/-!
# The tensor product with the regular module

Let `N` be a differential graded `(A, B)`-bimodule. Then `A ⊗_A N ≅ N` as differential graded
`B`-modules, and `A ⊗_A^𝐋 N ≅ N` in `D(B, d)`.

## Main definitions

* `DifferentialGraded.Bimodule.tensorRegularIso`: the isomorphism `A ⊗_A N ≅ N`.
* `DifferentialGraded.Bimodule.tensorShiftRegularIso`: the isomorphism `A[k] ⊗_A N ≅ N[k]`.
* `DifferentialGraded.Bimodule.derivedTensorRegularIso`: the isomorphism `A ⊗_A^𝐋 N ≅ N`.
* `DifferentialGraded.Bimodule.derivedTensorShiftRegularIso`: the isomorphism `A[k] ⊗_A^𝐋 N ≅ N[k]`.

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
* [Stacks Project, Tag 0FQN](https://stacks.math.columbia.edu/tag/0FQN)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

open DifferentialGradedModule

/-- The left action of a homogeneous element of `A` on a homogeneous element of the bimodule,
read off the total action. -/
private theorem leftActionTotal_coe (N : Bimodule A B) {n q : ℤ} (a : A.grading n)
    (y : N.rightModule.grading q) :
    leftActionTotal A B N.rightModule N.leftAction.1 (a : A.A) (y : N.rightModule.M) =
      ((show N.rightModule.grading (q + n) from
        (N.leftAction.1.action n a).v q (q + n) (by lia) y) : N.rightModule.M) := by
  rw [leftActionTotal_apply A B N.rightModule N.leftAction.1 n a,
    totalizeCochain_apply_of_eq B N.rightModule n q (q + n) rfl
      (N.leftAction.1.action n a) y]
  rfl

/-- The total left action is right `B`-linear in the second variable, for an arbitrary scalar of
`A` and an arbitrary scalar of `B`. -/
private theorem leftActionTotal_op_smul (N : Bimodule A B) (a : A.A) (b : B.A)
    (y : N.rightModule.M) :
    leftActionTotal A B N.rightModule N.leftAction.1 a (MulOpposite.op b • y) =
      MulOpposite.op b • leftActionTotal A B N.rightModule N.leftAction.1 a y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp
    | add b b' hb hb' => simp only [MulOpposite.op_add, add_smul, map_add, hb, hb']
    | @homogeneous q b =>
      exact leftActionTotal_commutes A B N.rightModule N.leftAction.1 N.leftAction.2 a b y

/-- The left action of `A` on the bimodule `N`, as a balanced bilinear map out of the regular
module. -/
private noncomputable def regularBilinear (N : Bimodule A B) :
    BalancedBilinearMap (regularModule A) N N.rightModule where
  toLinearMap := leftActionTotal A B N.rightModule N.leftAction.1
  map_grading p q x y := by
    rw [add_comm p q]
    exact leftActionTotal_apply_mem A B N.rightModule N.leftAction.1 x y
  map_d p x y := leftActionTotal_leibniz A B N.rightModule N.leftAction.1 x y
  balance p q n x y a := by
    rw [op_smul_eq_mul, leftActionTotal_mul A B N.rightModule N.leftAction.1 x a,
      Module.End.mul_apply, ← leftActionTotal_apply A B N.rightModule N.leftAction.1 n a,
      ← leftActionTotal_apply A B N.rightModule N.leftAction.1 p x, leftActionTotal_coe N a y]
  map_right x y b := leftActionTotal_op_smul N x b y

/-- The inclusion `y ↦ 1 ⊗ y` of the bimodule into `A ⊗_A N`. -/
private noncomputable def regularTensorInv (N : Bimodule A B) :
    DifferentialGradedModule.Hom N.rightModule (tensorObj N (regularModule A)) where
  toFun := (tensorPure N (regularModule A)).toLinearMap (1 : A.A)
  map_smul y b := (tensorPure N (regularModule A)).map_right (1 : A.A) y b
  map_grading n y hy := by
    have h := (tensorPure N (regularModule A)).map_grading 0 n
      ⟨(1 : A.A), SetLike.one_mem_graded A.grading⟩ ⟨y, hy⟩
    rwa [zero_add] at h
  map_d := by
    refine LinearMap.ext fun y ↦ ?_
    have h := (tensorPure N (regularModule A)).map_d 0
      ⟨(1 : A.A), SetLike.one_mem_graded A.grading⟩ y
    rw [show (regularModule A).d
        ((⟨(1 : A.A), SetLike.one_mem_graded A.grading⟩ : (regularModule A).grading 0) :
          (regularModule A).M) = 0 from DifferentialGradedAlgebra.d_one A,
      map_zero, LinearMap.zero_apply, zero_add] at h
    simpa using h.symm

/-- In `A ⊗_A N` the pure tensor `1 ⊗ a y` equals `a ⊗ y`. -/
private theorem pure_one_leftActionTotal (N : Bimodule A B) (a : A.A)
    (y : N.rightModule.M) :
    (tensorPure N (regularModule A)).toLinearMap (1 : A.A)
        (leftActionTotal A B N.rightModule N.leftAction.1 a y) =
      (tensorPure N (regularModule A)).toLinearMap a y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | @homogeneous n a =>
    induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | @homogeneous q y =>
      have hb := (tensorPure N (regularModule A)).balance 0 q n
        ⟨(1 : A.A), SetLike.one_mem_graded A.grading⟩ y a
      rw [op_smul_eq_mul, one_mul] at hb
      rw [leftActionTotal_coe N a y]
      exact hb.symm

/-- The homomorphism `A ⊗_A N → N` with `a ⊗ y ↦ a y`, from the universal property of the
relative tensor product. -/
private noncomputable def regularTensorHom (N : Bimodule A B) :
    DifferentialGradedModule.Hom (tensorObj N (regularModule A)) N.rightModule :=
  ((tensorDGFunctor N).universal (regularModule A) N.rightModule (regularBilinear N)).choose

/-- The homomorphism `A ⊗_A N → N` sends the pure tensor `a ⊗ y` to `a y`. -/
private theorem regularTensorHom_pure (N : Bimodule A B) (a : A.A) (y : N.rightModule.M) :
    (regularTensorHom N).toFun
        ((tensorPure N (regularModule A)).toLinearMap a y) =
      leftActionTotal A B N.rightModule N.leftAction.1 a y :=
  ((tensorDGFunctor N).universal (regularModule A) N.rightModule
    (regularBilinear N)).choose_spec.1 a y

/-- The isomorphism `A ⊗_A N ≅ N`, `a ⊗ y ↦ a y`, of differential graded `B`-modules. -/
@[no_expose]
noncomputable def tensorRegularIso (N : Bimodule A B) : tensorObj N (regularModule A) ≅
    N.rightModule where
  hom := regularTensorHom N
  inv := regularTensorInv N
  hom_inv_id := tensorObj_hom_ext N (regularModule A) _ (𝟙 _) fun a y ↦
    (congrArg (regularTensorInv N).toFun (regularTensorHom_pure N a y)).trans
      (pure_one_leftActionTotal N a y)
  inv_hom_id := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun y ↦
    (regularTensorHom_pure N (1 : A.A) y).trans
      (LinearMap.congr_fun (leftActionTotal_one A B N.rightModule N.leftAction.1) y)

/-- The isomorphism `A ⊗_A N ≅ N` sends `a ⊗ y` to `a y`. -/
theorem tensorRegularIso_hom_pure (N : Bimodule A B) (a : A.A) (y : N.rightModule.M) :
    (tensorRegularIso N).hom.toFun ((tensorPure N (regularModule A)).toLinearMap a y) =
      leftActionTotal A B N.rightModule N.leftAction.1 a y :=
  regularTensorHom_pure N a y

/-- The isomorphism `A[k] ⊗_A N ≅ N[k]`, `a ⊗ y ↦ a y`. -/
@[no_expose]
noncomputable def tensorShiftRegularIso (N : Bimodule A B) (k : ℤ) :
    tensorObj N (shift (regularModule A) k) ≅ shift N.rightModule k :=
  (tensorShiftIso N (regularModule A) k).symm ≪≫
    (DifferentialGradedModule.shiftFunctor B k).mapIso (tensorRegularIso N)

/-- The isomorphism `A[k] ⊗_A N ≅ N[k]` sends `a ⊗ y` to `a y`. -/
theorem tensorShiftRegularIso_hom_pure (N : Bimodule A B) (k : ℤ)
    (a : (shift (regularModule A) k).M) (y : N.rightModule.M) :
    (tensorShiftRegularIso N k).hom.toFun
        ((tensorPure N (shift (regularModule A) k)).toLinearMap a y) =
      leftActionTotal A B N.rightModule N.leftAction.1 a y :=
  (congrArg (tensorRegularIso N).hom.toFun (tensorShiftIso_inv_pure N (regularModule A) k a
    y)).trans
    (tensorRegularIso_hom_pure N a y)

/-- The isomorphism `A ⊗_A^𝐋 N ≅ N` in `D(B, d)`. -/
@[no_expose]
noncomputable def derivedTensorRegularIso (N : Bimodule A B) :
    (derivedTensorFunctor N).obj
        ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A)) ≅
      (toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule := by
  have := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N
    ((toHomotopyCategory A).obj (regularModule A))
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
  exact asIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory A).obj (regularModule A))) ≪≫
    (quasiIsomorphisms B).Q.mapIso
      ((Iso.app (tensorCompFunctorQuotientIso N) (regularModule A)).symm ≪≫
        (toHomotopyCategory B).mapIso (tensorRegularIso N))

/-- The isomorphism `A[k] ⊗_A^𝐋 N ≅ N[k]` in `D(B, d)`. -/
@[no_expose]
noncomputable def derivedTensorShiftRegularIso (N : Bimodule A B) (k : ℤ) :
    (derivedTensorFunctor N).obj
        (((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))⟦k⟧) ≅
      ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule)⟦k⟧ :=
  ((derivedTensorFunctor N).commShiftIso k).app
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A)) ≪≫
    (CategoryTheory.shiftFunctor (derivedCategory B) k).mapIso (derivedTensorRegularIso N)

end DifferentialGraded.Bimodule

end
