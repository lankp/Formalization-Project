/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/TensorProduct/PushoutAction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The action of `A ⊗_R B` on `M ⊗_R N`

Let `M` be a module over the `R`-algebra `A`, `N` a module over the `R`-algebra `B`, and
`T = A ⊗_R B`. Then `T` acts on `M ⊗_R N` by `(a ⊗ b) • (m ⊗ n) = (a • m) ⊗ (b • n)`.

## Main definitions

* `DCAG.TensorProductPushout.rightModule`: the action of `B` on `M ⊗_R N`.
* `DCAG.TensorProductPushout.pushoutModule`: the action of `T` on `M ⊗_R N`.
* `DCAG.TensorProductPushout.cancelBaseChangePushout`: the `T`-linear isomorphism
  `(T ⊗_A M) ⊗_T (T ⊗_B N) ≃ M ⊗_R N`.

## Implementation notes

The actions are local instances, since they would give two actions of `S` on `S ⊗_R S`. The instance
`rightModule` has low priority: it also matches the action of `R` on `M ⊗_R N`, to which it is not
equal by definition.
-/

@[expose] public noncomputable section

open TensorProduct

namespace DCAG.TensorProductPushout

universe u v w x y

variable (R : Type u) (A : Type v) (B : Type w) (M : Type x) (N : Type y)
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

/-! ### The action of `B` on `M ⊗_R N` through the right factor -/

/-- The representation of `B` on `M ⊗[R] N` by its action on the right factor: `b` acts as
`id_M ⊗ (b • ·)`. This is the ring homomorphism underlying
`DCAG.TensorProductPushout.rightModule`. -/
def rightEnd : B →+* Module.End R (M ⊗[R] N) where
  toFun b := LinearMap.lTensor M (Algebra.lsmul R R N b : N →ₗ[R] N)
  map_one' := by
    change LinearMap.lTensor M (Algebra.lsmul R R N 1 : N →ₗ[R] N) = LinearMap.id
    rw [map_one, Module.End.one_eq_id, LinearMap.lTensor_id]
  map_mul' b b' := by
    change LinearMap.lTensor M (Algebra.lsmul R R N (b * b') : N →ₗ[R] N) =
      (LinearMap.lTensor M (Algebra.lsmul R R N b : N →ₗ[R] N)).comp
        (LinearMap.lTensor M (Algebra.lsmul R R N b' : N →ₗ[R] N))
    rw [map_mul]
    exact LinearMap.lTensor_comp _ _ _
  map_zero' := by simp
  map_add' b b' := by simp

/-- The action of `B` on `M ⊗[R] N` through the right factor, `b • (m ⊗ n) = m ⊗ (b • n)`. -/
@[instance_reducible]
def rightModule : Module B (M ⊗[R] N) :=
  Module.compHom _ (rightEnd R B M N)

attribute [local instance 10] rightModule

/-- Under `DCAG.TensorProductPushout.rightModule`, `b • (m ⊗ n) = m ⊗ (b • n)`. -/
@[simp]
theorem rightModule_smul_tmul (b : B) (m : M) (n : N) :
    (b • (m ⊗ₜ[R] n) : M ⊗[R] N) = m ⊗ₜ[R] (b • n) := rfl

/-- The `R`-action on `M ⊗[R] N` factors through the `B`-action of
`DCAG.TensorProductPushout.rightModule`. -/
theorem rightModule_isScalarTower : IsScalarTower R B (M ⊗[R] N) where
  smul_assoc r b x := by
    induction x <;> simp_all [smul_assoc, TensorProduct.tmul_smul]

attribute [local instance] rightModule_isScalarTower

/-- The `A`-action on the left factor of `M ⊗[R] N` and the `B`-action on the right factor
commute. -/
@[ega "III 6.4.1" "special case"]
theorem smulCommClass_right : SMulCommClass A B (M ⊗[R] N) where
  smul_comm a b x := by
    induction x <;> simp_all [TensorProduct.smul_tmul']

attribute [local instance] smulCommClass_right

/-! ### The action of `A ⊗_R B` on `M ⊗_R N` -/

/-- The action of `A ⊗[R] B` on `M ⊗[R] N` given by `(a ⊗ b) • (m ⊗ n) = (a • m) ⊗ (b • n)`. -/
@[instance_reducible, ega "III 6.4.1" "special case"]
def pushoutModule : Module (A ⊗[R] B) (M ⊗[R] N) :=
  TensorProduct.Algebra.module

attribute [local instance 10] pushoutModule

/-- Under `DCAG.TensorProductPushout.pushoutModule`, a pure tensor `a ⊗ b` acts on `x` as
`a • b • x`. -/
@[simp]
theorem pushoutModule_smul_apply (a : A) (b : B) (x : M ⊗[R] N) :
    ((a ⊗ₜ[R] b : A ⊗[R] B) • x) = a • b • x := rfl

/-- For the action of `DCAG.TensorProductPushout.pushoutModule`, a pure tensor of `A ⊗[R] B`
acts on a pure tensor of `M ⊗[R] N` factor by factor: `(a ⊗ b) • (m ⊗ n) = (a • m) ⊗ (b • n)`. -/
@[simp]
theorem pushoutModule_smul_tmul_tmul (a : A) (b : B) (m : M) (n : N) :
    ((a ⊗ₜ[R] b : A ⊗[R] B) • (m ⊗ₜ[R] n) : M ⊗[R] N) = (a • m) ⊗ₜ[R] (b • n) := rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The structure map `B → A ⊗[R] B` of `Algebra.TensorProduct.rightAlgebra` is `b ↦ 1 ⊗ b`. -/
theorem pushoutModule_algebraMap_apply (b : B) :
    algebraMap B (A ⊗[R] B) b = 1 ⊗ₜ[R] b :=
  Algebra.TensorProduct.right_algebraMap_apply b

/-- The `B`-action on `M ⊗[R] N` is the restriction of the `A ⊗[R] B`-action along
`b ↦ 1 ⊗ b`. -/
theorem pushoutModule_isScalarTower : IsScalarTower B (A ⊗[R] B) (M ⊗[R] N) :=
  IsScalarTower.of_algebraMap_smul fun b x ↦ by
    rw [pushoutModule_algebraMap_apply (A := A), pushoutModule_smul_apply, one_smul]

attribute [local instance] pushoutModule_isScalarTower

/-! ### The cancellation, `A ⊗_R B`-linearly -/

variable {M N}

/-- The inverse of `DCAG.TensorProductPushout.cancelBaseChange` commutes with the action of
`A ⊗[R] B`. -/
theorem cancelBaseChange_symm_smul (c : A ⊗[R] B) (z : M ⊗[R] N) :
    (cancelBaseChange R A B M N).symm (c • z) =
      c • (cancelBaseChange R A B M N).symm z := by
  induction c with
  | add c c' hc hc' => rw [add_smul, map_add, hc, hc', add_smul]
  | tmul a b =>
    induction z with
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
    | tmul m n =>
      rw [pushoutModule_smul_tmul_tmul, cancelBaseChange_symm_tmul, cancelBaseChange_symm_tmul,
        TensorProduct.smul_tmul' (R := A ⊗[R] B),
        show ((a ⊗ₜ[R] b : A ⊗[R] B) • ((1 : A ⊗[R] B) ⊗ₜ[A] m) : (A ⊗[R] B) ⊗[A] M)
            = (a ⊗ₜ[R] b : A ⊗[R] B) ⊗ₜ[A] m by
          rw [TensorProduct.smul_tmul' (R := A), smul_eq_mul, mul_one]]
      refine (cancelBaseChange R A B M N).injective ?_
      rw [cancelBaseChange_one_tmul, show (1 : A ⊗[R] B) = 1 ⊗ₜ[R] 1 from
          Algebra.TensorProduct.one_def, cancelBaseChange_tmul_tmul, mul_one, mul_one]

/-- `DCAG.TensorProductPushout.cancelBaseChange` commutes with the action of `A ⊗[R] B`. -/
theorem cancelBaseChange_smul (c : A ⊗[R] B)
    (x : ((A ⊗[R] B) ⊗[A] M) ⊗[A ⊗[R] B] ((A ⊗[R] B) ⊗[B] N)) :
    cancelBaseChange R A B M N (c • x) = c • cancelBaseChange R A B M N x :=
  (cancelBaseChange R A B M N).symm.injective <| by
    rw [LinearEquiv.symm_apply_apply, cancelBaseChange_symm_smul,
      LinearEquiv.symm_apply_apply]

variable (M N)

/-- The isomorphism `cancelBaseChange` as an `A ⊗[R] B`-linear map. -/
def cancelBaseChangePushout :
    ((A ⊗[R] B) ⊗[A] M) ⊗[A ⊗[R] B] ((A ⊗[R] B) ⊗[B] N) ≃ₗ[A ⊗[R] B] M ⊗[R] N :=
  { cancelBaseChange R A B M N with map_smul' := cancelBaseChange_smul R A B }

/-- `DCAG.TensorProductPushout.cancelBaseChangePushout` agrees with
`DCAG.TensorProductPushout.cancelBaseChange` as a function. -/
@[simp]
theorem cancelBaseChangePushout_apply
    (x : ((A ⊗[R] B) ⊗[A] M) ⊗[A ⊗[R] B] ((A ⊗[R] B) ⊗[B] N)) :
    cancelBaseChangePushout R A B M N x = cancelBaseChange R A B M N x := rfl

/-- The inverse of `DCAG.TensorProductPushout.cancelBaseChangePushout` agrees with the inverse
of `DCAG.TensorProductPushout.cancelBaseChange` as a function. -/
@[simp]
theorem cancelBaseChangePushout_symm_apply (z : M ⊗[R] N) :
    (cancelBaseChangePushout R A B M N).symm z = (cancelBaseChange R A B M N).symm z := rfl

variable {M N}

/-- `DCAG.TensorProductPushout.cancelBaseChangePushout` sends `(1 ⊗ m) ⊗ (1 ⊗ n)` to `m ⊗ n`. -/
theorem cancelBaseChangePushout_one_tmul (m : M) (n : N) :
    cancelBaseChangePushout R A B M N
        (((1 : A ⊗[R] B) ⊗ₜ m) ⊗ₜ ((1 : A ⊗[R] B) ⊗ₜ n)) = m ⊗ₜ n :=
  cancelBaseChange_one_tmul R A B m n

end DCAG.TensorProductPushout
