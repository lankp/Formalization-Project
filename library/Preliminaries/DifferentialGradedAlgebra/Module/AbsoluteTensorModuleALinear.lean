/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleALinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModule
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra

/-!
# The decomposition of `L ⊗_R N` for a module `N` in degree zero

Let `A` be a commutative algebra over a commutative ring `R`, `L` a right differential graded module
over a differential graded `R`-algebra, and `N` a right differential graded module over `A` placed
in degree zero. The decomposition `⨁_{p + q = n} L^p ⊗_R N^q ≅ (L ⊗_R N)^n` is `A`-linear for the
action of `A` on the second factor, and `L^p ⊗_R N^q ≅ (A ⊗_R L^p) ⊗_A N^q`.

## Main definitions

* `DifferentialGradedModule.absModComponentAEquiv`: the `A`-linear decomposition of `(L ⊗_R N)^n`
* `DifferentialGradedModule.absModSummandBaseChange`: the isomorphism
  `(A ⊗_R L^p) ⊗_A N^q ≅ L^p ⊗_R N^q`

## Main results

* `DifferentialGradedModule.absModSummandToGrading_differential_linear`: the differential on the
  image of `(A ⊗_R L^p) ⊗_A N^q`

## References

* [Stacks Project, Tag 09JI](https://stacks.math.columbia.edu/tag/09JI)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

universe u

namespace DifferentialGradedModule

open DifferentialGradedAlgebra

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

attribute [local instance] DifferentialGradedModule.degreeZeroOppositeModule
  DifferentialGradedModule.degreeZeroOppositeModule_isScalarTower
  DifferentialGradedModule.degreeZeroComponentModule

/-- The `R`-action and the `A`-action on a homogeneous component of a differential graded module
over `A` in degree zero commute: on the whole module they are the scalar action and the right
action, which commute. -/
theorem degreeZeroComponent_smulCommClass
    (N : DifferentialGradedModule.{u, u, u} (degreeZero R A)) (q : ℤ) :
    SMulCommClass R A (N.grading q) :=
  ⟨fun r a x ↦ Subtype.ext (smul_comm (MulOpposite.op a) r (x : N.M)).symm⟩

/-- The `A`-action on a homogeneous component of a differential graded module over `A` in degree
zero is compatible with the `R`-action on `A`. -/
theorem degreeZeroComponent_isScalarTower
    (N : DifferentialGradedModule.{u, u, u} (degreeZero R A)) (q : ℤ) :
    IsScalarTower R A (N.grading q) := by
  refine ⟨fun r a x ↦ Subtype.ext ?_⟩
  change MulOpposite.op (r • a) • (x : N.M) = r • (MulOpposite.op a • (x : N.M))
  rw [MulOpposite.op_smul]
  exact smul_assoc r (MulOpposite.op a) (x : N.M)

attribute [local instance] degreeZeroComponent_smulCommClass degreeZeroComponent_isScalarTower

/-- On a homogeneous component, `a ∈ A` acts by the right action of `a`. -/
theorem degreeZeroComponent_smul_coe
    (M : DifferentialGradedModule.{u, u, u} (degreeZero R A)) (n : ℤ) (a : A)
    (x : M.grading n) :
    ((a • x : M.grading n) : M.M) = MulOpposite.op a • (x : M.M) := rfl

attribute [local instance] absModRightModule absModRightScalarTower absModDecomposition

variable {A₁ : DifferentialGradedAlgebra.{u, u} R}
  (L : DifferentialGradedModule.{u, u, u} A₁)
  (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))

/-- The right action of `A` on `L ⊗_R N`. -/
@[instance_reducible]
def absModOppositeModule : Module Aᵐᵒᵖ (L.M ⊗[R] N.M) := absModRightModule L N

attribute [local instance] absModOppositeModule

/-- The `A`-module structure on `(L ⊗_R N)^n`. -/
@[instance_reducible]
def absModGradingModule (n : ℤ) : Module A ((absoluteTensorModule L N).grading n) :=
  degreeZeroComponentModule (R := R) (A := A) (absoluteTensorModule L N) n

attribute [local instance] absModGradingModule

/-- The `A`-action on the bigraded summand `L^p ⊗_R N^q`, on the second factor. -/
@[instance_reducible]
def absModSummandModule (p q : ℤ) : Module A (L.grading p ⊗[R] N.grading q) :=
  (TensorProduct.comm R (L.grading p) (N.grading q)).toAddEquiv.module A

attribute [local instance] absModSummandModule

/-- The `R`- and `A`-actions on the bigraded summand `L^p ⊗_R N^q` form a scalar tower. -/
theorem absModSummand_isScalarTower (p q : ℤ) :
    IsScalarTower R A (L.grading p ⊗[R] N.grading q) :=
  (TensorProduct.comm R (L.grading p) (N.grading q)).isScalarTower A

attribute [local instance] absModSummand_isScalarTower

/-- The `A`-action on the bigraded summand `L^p ⊗_R N^q` acts on the second factor of a pure
tensor: `a • (x ⊗ y) = x ⊗ (a • y)`. -/
theorem absModSummand_smul_tmul (p q : ℤ) (a : A) (x : L.grading p) (y : N.grading q) :
    a • (x ⊗ₜ[R] y : L.grading p ⊗[R] N.grading q) = x ⊗ₜ[R] (a • y) := by
  change (TensorProduct.comm R (N.grading q) (L.grading p))
    (a • (TensorProduct.comm R (L.grading p) (N.grading q)) (x ⊗ₜ[R] y)) = _
  simp [TensorProduct.smul_tmul']

/-- The inclusion of a single bigraded summand into the direct sum is `A`-linear, on a pure
tensor. -/
theorem absModComponents_smul_of (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}) (a : A)
    (z : L.grading pq.val.1 ⊗[R] N.grading pq.val.2) :
    a • (DirectSum.of (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
          L.grading pq.val.1 ⊗[R] N.grading pq.val.2) pq z) =
      DirectSum.of (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
        L.grading pq.val.1 ⊗[R] N.grading pq.val.2) pq (a • z) := by
  simpa only [DirectSum.lof_eq_of] using ((DirectSum.lof A {pq : ℤ × ℤ // pq.1 + pq.2 = n}
    (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
      L.grading pq.val.1 ⊗[R] N.grading pq.val.2) pq).map_smul a z).symm

/-- On `(L ⊗_R N)^n`, `a ∈ A` acts by the right action of `a`. -/
theorem absModGrading_smul_coe (n : ℤ) (a : A)
    (z : (absoluteTensorModule L N).grading n) :
    ((a • z : (absoluteTensorModule L N).grading n) : L.M ⊗[R] N.M) =
      MulOpposite.op a • (z : L.M ⊗[R] N.M) :=
  degreeZeroComponent_smul_coe (absoluteTensorModule L N) n a z

/-- On `(L ⊗_R N)^n`, the element `a ∈ A` sends `x ⊗ y` to `x ⊗ a y`. -/
theorem absModGrading_smul_tmul (p q : ℤ) (a : A) (x : L.grading p) (y : N.grading q) :
    MulOpposite.op a • ((x : L.M) ⊗ₜ[R] (y : N.M)) =
      (x : L.M) ⊗ₜ[R] ((a • y : N.grading q) : N.M) :=
  (absMod_smul_tmul L N (x : L.M) (y : N.M) a).trans
    (congrArg (fun w : N.M ↦ ((x : L.M) ⊗ₜ[R] w))
      (degreeZeroComponent_smul_coe N q a y).symm)

private theorem absModComponentEquiv_lof_tmul (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n})
    (x : L.grading pq.1.1) (y : N.grading pq.1.2) :
    ((absModComponentEquiv L N n (DirectSum.lof R _ _ pq (x ⊗ₜ[R] y)) : absModGrading L N n) :
      L.M ⊗[R] N.M) = x.1 ⊗ₜ[R] y.1 :=
  (absModComponentEquiv_coe L N n _).trans (absModFiberMap_lof_tmul L N n pq x y)

/-- The `A`-linear isomorphism `⨁_{p + q = n} L^p ⊗_R N^q ≅ (L ⊗_R N)^n`. -/
def absModComponentAEquiv (n : ℤ) :
    absModComponents L N n ≃ₗ[A] (absoluteTensorModule L N).grading n where
  toFun := absModComponentEquiv L N n
  map_add' := map_add _
  map_smul' a z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z w hz hw => simp only [smul_add, map_add, hz, hw]
    | of pq z =>
      rw [absModComponents_smul_of L N n pq a z]
      induction z using TensorProduct.inductionOn with
      | add z w hz hw => simp only [smul_add, map_add, hz, hw]
      | tmul x y =>
        refine Subtype.ext ?_
        rw [RingHom.id_apply, absModGrading_smul_coe L N n a]
        simp only [← DirectSum.lof_eq_of (R := R)]
        rw [absModSummand_smul_tmul L N pq.val.1 pq.val.2 a x y]
        exact (absModComponentEquiv_lof_tmul L N n pq x (a • y)).trans
          ((absModGrading_smul_tmul L N pq.val.1 pq.val.2 a x y).symm.trans
            (congrArg _ (absModComponentEquiv_lof_tmul L N n pq x y)).symm)
  invFun := (absModComponentEquiv L N n).symm
  left_inv := (absModComponentEquiv L N n).left_inv
  right_inv := (absModComponentEquiv L N n).right_inv

/-- The underlying element of `L ⊗_R N` of the image of `z` under `absModComponentAEquiv` is
`absModFiberMap L N n z`. -/
@[simp] theorem absModComponentAEquiv_coe_apply (n : ℤ) (z : absModComponents L N n) :
    ((absModComponentAEquiv L N n z : (absoluteTensorModule L N).grading n) :
      L.M ⊗[R] N.M) = absModFiberMap L N n z := rfl

/-- `absModComponentAEquiv` sends the pure tensor `x ⊗ y` in the summand indexed by `pq` to
`x ⊗ y` in `L ⊗_R N`. -/
theorem absModComponentAEquiv_lof_tmul (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n})
    (x : L.grading pq.val.1) (y : N.grading pq.val.2) :
    ((absModComponentAEquiv L N n (DirectSum.lof R _ _ pq (x ⊗ₜ[R] y)) :
        (absoluteTensorModule L N).grading n) : L.M ⊗[R] N.M) =
      ((x : L.M) ⊗ₜ[R] (y : N.M)) := by
  rw [absModComponentAEquiv_coe_apply, absModFiberMap_lof_tmul]

/-- The interchange of the two factors of a bigraded summand, as an `A`-linear equivalence: the
`A`-action is on the `N`-factor on both sides. -/
def absModSummandComm (p q : ℤ) :
    N.grading q ⊗[R] L.grading p ≃ₗ[A] L.grading p ⊗[R] N.grading q where
  toFun := TensorProduct.comm R (N.grading q) (L.grading p)
  map_add' := map_add _
  map_smul' a z := by
    simp only [RingHom.id_apply]
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [smul_add, map_add, hz, hw]
    | tmul y x =>
      rw [TensorProduct.smul_tmul' a y (x : L.grading p), TensorProduct.comm_tmul,
        TensorProduct.comm_tmul, absModSummand_smul_tmul L N p q a x y]
  invFun := (TensorProduct.comm R (N.grading q) (L.grading p)).symm
  left_inv := (TensorProduct.comm R (N.grading q) (L.grading p)).left_inv
  right_inv := (TensorProduct.comm R (N.grading q) (L.grading p)).right_inv

/-- `absModSummandComm` sends `y ⊗ x` to `x ⊗ y`. -/
@[simp] theorem absModSummandComm_tmul (p q : ℤ) (y : N.grading q) (x : L.grading p) :
    absModSummandComm L N p q (y ⊗ₜ[R] x) = x ⊗ₜ[R] y := rfl

/-- The `A`-linear isomorphism `(A ⊗_R L^p) ⊗_A N^q ≅ L^p ⊗_R N^q`, `(a ⊗ x) ⊗ y ↦ x ⊗ a y`. -/
def absModSummandBaseChange (p q : ℤ) :
    (A ⊗[R] L.grading p) ⊗[A] N.grading q ≃ₗ[A] L.grading p ⊗[R] N.grading q :=
  ((TensorProduct.comm A (A ⊗[R] L.grading p) (N.grading q)).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A
      (N.grading q) (L.grading p))).trans
    (absModSummandComm L N p q)

/-- `absModSummandBaseChange` sends `(a ⊗ x) ⊗ y` to `x ⊗ (a • y)`. -/
theorem absModSummandBaseChange_tmul (p q : ℤ) (a : A) (x : L.grading p) (y : N.grading q) :
    absModSummandBaseChange L N p q ((a ⊗ₜ[R] x) ⊗ₜ[A] y) = x ⊗ₜ[R] (a • y) := by
  simp only [absModSummandBaseChange, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, absModSummandComm_tmul]

/-- The inclusion of a bigraded summand into the direct sum, as an `A`-linear map. -/
def absModSummandLof (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}) :
    (L.grading pq.val.1 ⊗[R] N.grading pq.val.2) →ₗ[A] absModComponents L N n :=
  DirectSum.lof A {pq : ℤ × ℤ // pq.1 + pq.2 = n}
    (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
      L.grading pq.val.1 ⊗[R] N.grading pq.val.2) pq

/-- The `A`-linear map `(A ⊗_R L^p) ⊗_A N^q → (L ⊗_R N)^n`, `(a ⊗ x) ⊗ y ↦ x ⊗ a y`, for
`p + q = n`. -/
def absModSummandToGrading (p q n : ℤ) (h : p + q = n) :
    ((A ⊗[R] L.grading p) ⊗[A] N.grading q) →ₗ[A] (absoluteTensorModule L N).grading n :=
  (absModComponentAEquiv L N n).toLinearMap ∘ₗ
    absModSummandLof L N n ⟨(p, q), h⟩ ∘ₗ (absModSummandBaseChange L N p q).toLinearMap

/-- The forward summand map on a pure tensor: `(a ⊗ x) ⊗ y` goes to the pure tensor `x ⊗ a y`. -/
theorem absModSummandToGrading_tmul (p q n : ℤ) (h : p + q = n) (a : A) (x : L.grading p)
    (y : N.grading q) :
    ((absModSummandToGrading L N p q n h ((a ⊗ₜ[R] x) ⊗ₜ[A] y) :
        (absoluteTensorModule L N).grading n) : L.M ⊗[R] N.M) =
      (x : L.M) ⊗ₜ[R] ((a • y : N.grading q) : N.M) := by
  simp only [absModSummandToGrading, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    absModSummandBaseChange_tmul]
  exact absModComponentAEquiv_lof_tmul L N n ⟨(p, q), h⟩ x (a • y)

/-- The `d₁` leg of the differential square: the differential of the left factor, base changed to
`A`, followed by the forward summand map, is the forward summand map followed by the first half of
the differential of `L ⊗_R N`. -/
theorem absModSummandToGrading_d_one (p q n : ℤ) (h : p + q = n) (a : A) (x : L.grading p)
    (y : N.grading q) :
    ((absModSummandToGrading L N (p + 1) q (n + 1) (by lia)
        ((LinearMap.baseChange A (L.gradedDifferential p)) (a ⊗ₜ[R] x) ⊗ₜ[A] y) :
        (absoluteTensorModule L N).grading (n + 1)) : L.M ⊗[R] N.M) =
      (L.d (x : L.M)) ⊗ₜ[R] ((a • y : N.grading q) : N.M) := by
  rw [LinearMap.baseChange_tmul,
    absModSummandToGrading_tmul L N (p + 1) q (n + 1) (by lia) a _ y]
  rfl

/-- The image of `(a ⊗ x) ⊗ d y` is `x ⊗ d (a y)`. -/
theorem absModSummandToGrading_d_two (p q n : ℤ) (h : p + q = n) (a : A) (x : L.grading p)
    (y : N.grading q) :
    ((absModSummandToGrading L N p (q + 1) (n + 1) (by lia)
        ((a ⊗ₜ[R] x) ⊗ₜ[A] (degreeZeroDifferential (A := A) N q y)) :
        (absoluteTensorModule L N).grading (n + 1)) : L.M ⊗[R] N.M) =
      (x : L.M) ⊗ₜ[R] N.d (((a • y : N.grading q) : N.M)) := by
  rw [absModSummandToGrading_tmul L N p (q + 1) (n + 1) (by lia) a x _,
    ← map_smul (degreeZeroDifferential (A := A) N q) a y]
  rfl

/-- The differential of the image of `(a ⊗ x) ⊗ y` is the image of
`(a ⊗ d x) ⊗ y + (-1)^p (a ⊗ x) ⊗ d y`. -/
theorem absModSummandToGrading_differential (p q n : ℤ) (h : p + q = n) (a : A)
    (x : L.grading p) (y : N.grading q) :
    absModDifferential L N
        ((absModSummandToGrading L N p q n h ((a ⊗ₜ[R] x) ⊗ₜ[A] y) :
          (absoluteTensorModule L N).grading n) : L.M ⊗[R] N.M) =
      ((absModSummandToGrading L N (p + 1) q (n + 1) (by lia)
          ((LinearMap.baseChange A (L.gradedDifferential p)) (a ⊗ₜ[R] x) ⊗ₜ[A] y) :
          (absoluteTensorModule L N).grading (n + 1)) : L.M ⊗[R] N.M) +
        (p.negOnePow : ℤ) •
          ((absModSummandToGrading L N p (q + 1) (n + 1) (by lia)
            ((a ⊗ₜ[R] x) ⊗ₜ[A] (degreeZeroDifferential (A := A) N q y)) :
            (absoluteTensorModule L N).grading (n + 1)) : L.M ⊗[R] N.M) := by
  rw [absModSummandToGrading_tmul L N p q n h a x y,
    absModSummandToGrading_d_one L N p q n h a x y,
    absModSummandToGrading_d_two L N p q n h a x y]
  exact absModDifferential_tmul L N p x _

/-- The composite of `(A ⊗_R L^p) ⊗_A N^q → (L ⊗_R N)^n` with the differential, as an equality of
linear maps. -/
theorem absModSummandToGrading_differential_linear (p q n : ℤ) (h : p + q = n) :
    (degreeZeroDifferential (A := A) (absoluteTensorModule L N) n) ∘ₗ
        (absModSummandToGrading L N p q n h) =
      (absModSummandToGrading L N (p + 1) q (n + 1) (by lia)) ∘ₗ
          LinearMap.rTensor (N.grading q)
            (LinearMap.baseChange A (L.gradedDifferential p)) +
        (p.negOnePow : ℤ) • ((absModSummandToGrading L N p (q + 1) (n + 1) (by lia)) ∘ₗ
          LinearMap.lTensor (A ⊗[R] L.grading p) (degreeZeroDifferential (A := A) N q)) := by
  refine TensorProduct.ext' fun w y ↦ ?_
  induction w using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      hu, hv]
  | tmul a x =>
    exact Subtype.ext (absModSummandToGrading_differential L N p q n h a x y)

end DifferentialGradedModule

end
