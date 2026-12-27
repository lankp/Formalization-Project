/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The first and the last factor of a tensor power of an algebra

For a commutative algebra `A` over a commutative ring `k`, the tensor power `⨂[k]^(n + 1) A` is
`A ⊗[k] ⨂[k]^n A` by splitting off the first factor, and `⨂[k]^n A ⊗[k] A` by splitting off the
last one, as algebras.  The two outer factors give a homomorphism from `A ⊗[k] A`.

## Main definitions

* `TensorPower.consAlgEquiv`: $a \otimes (a_1 \otimes \dots \otimes a_n) \mapsto
  a \otimes a_1 \otimes \dots \otimes a_n$.
* `TensorPower.snocAlgEquiv`: $(a_1 \otimes \dots \otimes a_n) \otimes a \mapsto
  a_1 \otimes \dots \otimes a_n \otimes a$.
* `TensorPower.outerFactors`: the homomorphism from `A ⊗[k] A` to `⨂[k]^(n + 1) A` given by the
  first and the last factor.
* `TensorPower.oneAlgEquiv`: the first tensor power of `A` is `A`.

## Tags

tensor power, bar resolution
-/

@[expose] public section

open scoped TensorProduct

namespace Fin

variable {α : Type*} {n : ℕ} (op : α → α → α)

/-- Contracting the first two entries of a tuple. -/
lemma contractNth_zero_cons (a : α) (w : Fin (n + 1) → α) :
    contractNth 0 op (cons a w : Fin (n + 2) → α) = cons (op a (w 0)) (tail w) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [contractNth_apply_of_eq _ _ _ _ rfl]
    simp
  · rw [contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp [tail]

/-- Contracting two consecutive entries of a tuple after the first entry. -/
lemma contractNth_succ_cons (j : Fin (n + 1)) (a : α) (w : Fin (n + 1) → α) :
    contractNth j.succ op (cons a w : Fin (n + 2) → α) = cons a (contractNth j op w) := by
  ext i
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · rw [contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp
  · simp only [contractNth, val_succ, add_lt_add_iff_right, add_left_inj, cons_succ,
      ← succ_castSucc]

end Fin

noncomputable section

namespace TensorPower

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] (n : ℕ)

/-! ### The first factor -/

/-- The `k`-linear equivalence `A ⊗[k] ⨂[k]^n A ≃ ⨂[k]^(n + 1) A` that adjoins a first factor. -/
def consLinearEquiv : A ⊗[k] ⨂[k]^n A ≃ₗ[k] ⨂[k]^(n + 1) A :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      (PiTensorProduct.lift.toLinearMap ∘ₗ
        (PiTensorProduct.tprod k (s := fun _ : Fin (n + 1) ↦ A)).curryLeft))
    (PiTensorProduct.lift (LinearMap.uncurryLeft
      { toFun a := (TensorProduct.mk k A (⨂[k]^n A) a).compMultilinearMap (PiTensorProduct.tprod k)
        map_add' a b := by ext; simp
        map_smul' r a := by ext; simp [TensorProduct.smul_tmul'] }))
    (by ext; simp)
    (by ext; simp)

/-- The linear equivalence $A \otimes_k A^{\otimes_k n} \cong A^{\otimes_k (n + 1)}$ sends
$a \otimes (v_1 \otimes \dots \otimes v_n)$ to $a \otimes v_1 \otimes \dots \otimes v_n$. -/
@[simp]
lemma consLinearEquiv_tmul_tprod (a : A) (v : Fin n → A) :
    consLinearEquiv k A n (a ⊗ₜ[k] PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 1) → A) := by
  simp [consLinearEquiv]

/-- Splitting off the first factor, `A ⊗[k] ⨂[k]^n A ≃ ⨂[k]^(n + 1) A`, as `k`-algebras. -/
def consAlgEquiv : A ⊗[k] ⨂[k]^n A ≃ₐ[k] ⨂[k]^(n + 1) A :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (consLinearEquiv k A n)
    (fun a b v w ↦ by
      induction v using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [add_mul, TensorProduct.tmul_add, map_add, hx, hy]
      | smul_tprod r v =>
        induction w using PiTensorProduct.induction_on with
        | add x y hx hy => simp only [mul_add, TensorProduct.tmul_add, map_add, hx, hy]
        | smul_tprod s w =>
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, TensorProduct.tmul_smul,
            map_smul, PiTensorProduct.tprod_mul_tprod, consLinearEquiv_tmul_tprod]
          congr 3
          ext i
          refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp)
    (by
      rw [PiTensorProduct.one_def, PiTensorProduct.one_def, consLinearEquiv_tmul_tprod]
      congr 1
      ext i
      refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp)

/-- The isomorphism of algebras $A \otimes_k A^{\otimes_k n} \cong A^{\otimes_k (n + 1)}$ sends
$a \otimes (v_1 \otimes \dots \otimes v_n)$ to $a \otimes v_1 \otimes \dots \otimes v_n$. -/
@[simp]
lemma consAlgEquiv_tmul_tprod (a : A) (v : Fin n → A) :
    consAlgEquiv k A n (a ⊗ₜ[k] PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 1) → A) :=
  consLinearEquiv_tmul_tprod k A n a v

/-! ### The last factor -/

/-- The `k`-linear equivalence `⨂[k]^n A ⊗[k] A ≃ ⨂[k]^(n + 1) A` that adjoins a last factor. -/
def snocLinearEquiv : ⨂[k]^n A ⊗[k] A ≃ₗ[k] ⨂[k]^(n + 1) A :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (PiTensorProduct.lift
      (PiTensorProduct.tprod k (s := fun _ : Fin (n + 1) ↦ A)).curryRight))
    (PiTensorProduct.lift (MultilinearMap.uncurryRight
      ((TensorProduct.mk k (⨂[k]^n A) A).compMultilinearMap (PiTensorProduct.tprod k))))
    (by ext; simp)
    (by ext; simp)

/-- The linear equivalence $A^{\otimes_k n} \otimes_k A \cong A^{\otimes_k (n + 1)}$ sends
$(v_1 \otimes \dots \otimes v_n) \otimes a$ to $v_1 \otimes \dots \otimes v_n \otimes a$. -/
@[simp]
lemma snocLinearEquiv_tprod_tmul (v : Fin n → A) (a : A) :
    snocLinearEquiv k A n (PiTensorProduct.tprod k v ⊗ₜ[k] a) =
      PiTensorProduct.tprod k (Fin.snoc v a : Fin (n + 1) → A) := by
  simp [snocLinearEquiv]

/-- Splitting off the last factor, `⨂[k]^n A ⊗[k] A ≃ ⨂[k]^(n + 1) A`, as `k`-algebras. -/
def snocAlgEquiv : ⨂[k]^n A ⊗[k] A ≃ₐ[k] ⨂[k]^(n + 1) A :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (snocLinearEquiv k A n)
    (fun v w a b ↦ by
      induction v using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [add_mul, TensorProduct.add_tmul, map_add, hx, hy]
      | smul_tprod r v =>
        induction w using PiTensorProduct.induction_on with
        | add x y hx hy => simp only [mul_add, TensorProduct.add_tmul, map_add, hx, hy]
        | smul_tprod s w =>
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← TensorProduct.smul_tmul',
            map_smul, PiTensorProduct.tprod_mul_tprod, snocLinearEquiv_tprod_tmul]
          congr 3
          ext i
          refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp)
    (by
      rw [PiTensorProduct.one_def, PiTensorProduct.one_def, snocLinearEquiv_tprod_tmul]
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp)

/-- The isomorphism of algebras $A^{\otimes_k n} \otimes_k A \cong A^{\otimes_k (n + 1)}$ sends
$(v_1 \otimes \dots \otimes v_n) \otimes a$ to $v_1 \otimes \dots \otimes v_n \otimes a$. -/
@[simp]
lemma snocAlgEquiv_tprod_tmul (v : Fin n → A) (a : A) :
    snocAlgEquiv k A n (PiTensorProduct.tprod k v ⊗ₜ[k] a) =
      PiTensorProduct.tprod k (Fin.snoc v a : Fin (n + 1) → A) :=
  snocLinearEquiv_tprod_tmul k A n v a

/-! ### The two outer factors -/

/-- The homomorphism $A \otimes_k A \to A^{\otimes_k (n + 1)}$ given by the first and the last
factor.  For `n = 0` it is the multiplication of `A`. -/
def outerFactors : A ⊗[k] A →ₐ[k] ⨂[k]^(n + 1) A :=
  Algebra.TensorProduct.productMap (PiTensorProduct.singleAlgHom (A := fun _ ↦ A) 0)
    (PiTensorProduct.singleAlgHom (A := fun _ ↦ A) (Fin.last n))

/-- The homomorphism $A \otimes_k A \to A^{\otimes_k (n + 1)}$ given by the first and the last
factor sends $a \otimes b$ to the product of the pure tensor with $a$ in the first place and $1$
elsewhere and the one with $b$ in the last place and $1$ elsewhere. -/
lemma outerFactors_tmul (a b : A) :
    outerFactors k A n (a ⊗ₜ[k] b) =
      PiTensorProduct.tprod k (Pi.mulSingle 0 a * Pi.mulSingle (Fin.last n) b) := by
  simp [outerFactors]

/-- An algebra is its first tensor power. -/
def oneAlgEquiv : A ≃ₐ[k] ⨂[k]^1 A :=
  AlgEquiv.ofBijective (PiTensorProduct.singleAlgHom (A := fun _ : Fin 1 ↦ A) 0) (by
    have h : (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ A) 0 : A → ⨂[k]^1 A) =
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 ↦ A) 0).symm := by
      ext a
      rw [LinearEquiv.eq_symm_apply]
      simp
    rw [h]
    exact LinearEquiv.bijective _)

/-- The isomorphism of $A$ with its first tensor power sends $a$ to the pure tensor with the single
factor $a$. -/
lemma oneAlgEquiv_apply (a : A) :
    oneAlgEquiv k A a = PiTensorProduct.tprod k (fun _ : Fin 1 ↦ a) := by
  refine congrArg (PiTensorProduct.tprod k) (funext fun i ↦ ?_)
  rw [Subsingleton.elim i 0]
  simp

/-- For $n = 0$ the homomorphism $A \otimes_k A \to A^{\otimes_k (n + 1)}$ given by the first and
the last factor is the multiplication of $A$, under the isomorphism of $A$ with its first tensor
power. -/
lemma outerFactors_zero (x : A ⊗[k] A) :
    outerFactors k A 0 x = oneAlgEquiv k A (Algebra.TensorProduct.lmul' k (S := A) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    exact Algebra.TensorProduct.productMap_apply_tmul _ _ a b
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The action of `A ⊗[k] A` on the two outer factors:
$(a \otimes b) \cdot (x \otimes v \otimes y) = ax \otimes v \otimes by$. -/
lemma outerFactors_tmul_mul_tprod_cons_snoc (a b x y : A) (v : Fin n → A) :
    outerFactors k A (n + 1) (a ⊗ₜ[k] b) *
        PiTensorProduct.tprod k (Fin.cons x (Fin.snoc v y : Fin (n + 1) → A) : Fin (n + 2) → A) =
      PiTensorProduct.tprod k
        (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → A) : Fin (n + 2) → A) := by
  rw [outerFactors_tmul, PiTensorProduct.tprod_mul_tprod]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i
  · simp
  · simp [Fin.succ_last]
  · simp [← Fin.succ_last]

/-- The first inclusion, `a ↦ a ⊗ 1`, acts on the first factor. -/
lemma outerFactors_tmul_one_mul_consAlgEquiv (a : A) (x : A ⊗[k] ⨂[k]^n A) :
    outerFactors k A n (a ⊗ₜ[k] 1) * consAlgEquiv k A n x =
      consAlgEquiv k A n ((a ⊗ₜ[k] 1) * x) := by
  rw [map_mul, outerFactors_tmul, PiTensorProduct.one_def, consAlgEquiv_tmul_tprod]
  congr 2
  ext i
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

/-- The second inclusion, `b ↦ 1 ⊗ b`, acts on the last factor of the tail. -/
lemma outerFactors_one_tmul_mul_consAlgEquiv (b : A) (x : A ⊗[k] ⨂[k]^(n + 1) A) :
    outerFactors k A (n + 1) (1 ⊗ₜ[k] b) * consAlgEquiv k A (n + 1) x =
      consAlgEquiv k A (n + 1) ((1 ⊗ₜ[k] outerFactors k A n (1 ⊗ₜ[k] b)) * x) := by
  rw [map_mul, outerFactors_tmul, outerFactors_tmul, consAlgEquiv_tmul_tprod]
  congr 2
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Pi.mulSingle_apply, ← Fin.succ_last]

/-- The element `a` in the first factor multiplies the first factor. -/
lemma outerFactors_tmul_one_mul_tprod (a : A) (w : Fin (n + 1) → A) :
    outerFactors k A n (a ⊗ₜ[k] 1) * PiTensorProduct.tprod k w =
      PiTensorProduct.tprod k
        (Fin.contractNth 0 (· * ·) (Fin.cons a w : Fin (n + 2) → A)) := by
  rw [outerFactors_tmul, PiTensorProduct.tprod_mul_tprod, Fin.contractNth_zero_cons]
  congr 1
  ext i
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [Fin.tail]

end TensorPower
