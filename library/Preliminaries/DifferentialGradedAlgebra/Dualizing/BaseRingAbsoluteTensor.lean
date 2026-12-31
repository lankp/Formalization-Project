/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseRingAbsoluteTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Dualizing.BaseBimodule
public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModule

/-!
# The tensor product over the base ring in degree zero

Let `R` be a commutative ring, `(B, d)` a differential graded `R`-algebra, `K` a right differential
graded module over `R` in degree zero, and `M` a differential graded `(R, B)`-bimodule. The tensor
product of `K` with the bimodule `M` is the tensor product over `R` of the underlying complexes, as
the left action of `R` on `M` is scalar multiplication.

## Main definitions

* `Dualizing.baseAbsBalanceIso`: the isomorphism of right differential graded `B`-modules

## Main results

* `Dualizing.leftAction_v_coe_eq_smul`: the left action of `R` on a bimodule is scalar
  multiplication

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGraded DifferentialGradedModule
open scoped TensorProduct DirectSum

universe u

namespace Dualizing

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower
  DifferentialGradedModule.absModDecomposition

variable {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, u} R)

/-- On every differential graded `(R, B)`-bimodule the left action of `R` in degree zero is scalar
multiplication. -/
theorem leftAction_v_coe_eq_smul (M : Bimodule (baseAlgebra R) B) {n : ℤ}
    (a : (baseAlgebra R).grading n) (p q : ℤ) (h : p + n = q) (x : M.rightModule.grading p) :
    ((show M.rightModule.grading q from
        ((M.leftAction.1.action n a).v p q h) x) : M.rightModule.M) =
      (a : R) • (x : M.rightModule.M) := by
  rw [baseLeftAction_unique M.rightModule.toCochainComplex M.leftAction.1]
  exact baseLeftAction_v_coe B M.rightModule a p q h x

/-- The pure tensor `(x, y) ↦ x ⊗ y`, as a balanced bilinear map over the base ring in degree
zero. Both actions being the scalar action, the balancing relation is `R`-bilinearity. -/
def baseAbsBalanced (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) :
    Bimodule.BalancedBilinearMap K M (absoluteTensorModule K M.rightModule) where
  toLinearMap := TensorProduct.mk R K.M M.rightModule.M
  map_grading p q x y := absModTmul_mem K M.rightModule p q _ _ x.property y.property
  map_d p x y := absModDifferential_tmul K M.rightModule p x y
  balance p q n x y a := by
    rw [leftAction_v_coe_eq_smul B M a q (q + n) (by lia) y]
    exact (congrArg
      (fun z : K.M ↦ (TensorProduct.mk R K.M M.rightModule.M z) (y : M.rightModule.M))
      (op_algebraMap_smul K (a : R) (x : K.M))).trans
      (TensorProduct.smul_tmul _ _ _)
  map_right x y b := (absMod_smul_tmul K M.rightModule x y b).symm

/-- The relative tensor product of `K` with `M` over the base ring placed in degree zero. -/
abbrev baseAbsRelative (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) : DifferentialGradedModule.{u, u, u} B :=
  Bimodule.tensorObj M K

/-- The universal pure tensors into the relative tensor product over the base ring in degree
zero. -/
abbrev baseAbsPure (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) :
    Bimodule.BalancedBilinearMap K M (baseAbsRelative B K M) :=
  Bimodule.tensorPure M K

/-- The universal pure tensors, as a bilinear map. -/
def baseAbsPureBilinear (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) :
    K.M →ₗ[R] M.rightModule.M →ₗ[R] (baseAbsRelative B K M).M :=
  (baseAbsPure B K M).toLinearMap

/-- The identification, as a homomorphism out of the relative tensor product: the unique
homomorphism of differential graded `B`-modules sending `x ⊗ y` to `x ⊗ y`. -/
def baseAbsForward (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) :
    baseAbsRelative B K M ⟶ absoluteTensorModule K M.rightModule :=
  ((Bimodule.tensorDGFunctor M).universal K
    (absoluteTensorModule K M.rightModule) (baseAbsBalanced B K M)).choose

/-- The map `baseAbsForward` sends the pure tensor `x ⊗ y` of the relative tensor product to the
pure tensor `x ⊗ y` of the absolute tensor product. -/
theorem baseAbsForward_pure (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) (x : K.M) (y : M.rightModule.M) :
    (baseAbsForward B K M).toFun (baseAbsPureBilinear B K M x y) =
      (x ⊗ₜ[R] y : K.M ⊗[R] M.rightModule.M) :=
  ((Bimodule.tensorDGFunctor M).universal K
    (absoluteTensorModule K M.rightModule) (baseAbsBalanced B K M)).choose_spec.1 x y

private theorem lift_baseAbsPureBilinear_d (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) (z : K.M ⊗[R] M.rightModule.M) :
    TensorProduct.lift (baseAbsPureBilinear B K M) (absModDifferential K M.rightModule z) =
      (baseAbsRelative B K M).d (TensorProduct.lift (baseAbsPureBilinear B K M) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    induction x using DirectSum.Decomposition.inductionOn K.grading with
    | zero => simp
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | @homogeneous p x =>
      rw [absModDifferential_tmul, map_add, map_zsmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact ((baseAbsPure B K M).map_d p x y).symm

/-- The inverse of the identification, as a homomorphism of differential graded `B`-modules. -/
def baseAbsInverse (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) :
    absoluteTensorModule K M.rightModule ⟶ baseAbsRelative B K M where
  toFun := TensorProduct.lift (baseAbsPureBilinear B K M)
  map_smul z b := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul x y =>
      rw [absMod_smul_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact (baseAbsPure B K M).map_right x y b
  map_grading n z hz := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, x, y, hx, hy, rfl, rfl⟩ := hz
      rw [TensorProduct.lift.tmul]
      exact (baseAbsPure B K M).map_grading p q ⟨x, hx⟩ ⟨y, hy⟩
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [map_add] using Submodule.add_mem _ ihx ihy
    | smul r x hx ih => simpa only [map_smul] using Submodule.smul_mem _ r ih
  map_d := LinearMap.ext fun z ↦ by exact lift_baseAbsPureBilinear_d B K M z

/-- The tensor product of `K` with the `(R, B)`-bimodule `M` is the tensor product over `R` of the
underlying complexes. -/
def baseAbsBalanceIso (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R))
    (M : Bimodule (baseAlgebra R) B) :
    baseAbsRelative B K M ≅ absoluteTensorModule K M.rightModule where
  hom := baseAbsForward B K M
  inv := baseAbsInverse B K M
  hom_inv_id := Bimodule.tensorObj_hom_ext M K _ _ fun x y ↦
    (congrArg (baseAbsInverse B K M).toFun (baseAbsForward_pure B K M x y)).trans
      (TensorProduct.lift.tmul (f' := baseAbsPureBilinear B K M) x y)
  inv_hom_id := by
    refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun x y ↦ ?_)
    change (baseAbsForward B K M).toFun
      (TensorProduct.lift (baseAbsPureBilinear B K M) (x ⊗ₜ[R] y)) = x ⊗ₜ[R] y
    rw [TensorProduct.lift.tmul]
    exact baseAbsForward_pure B K M x y

end Dualizing

end
