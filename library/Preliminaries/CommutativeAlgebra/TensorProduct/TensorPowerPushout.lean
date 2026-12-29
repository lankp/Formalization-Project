/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.LinearAlgebra.TensorPowerCons
public import Preliminaries.CommutativeAlgebra.TensorProduct.Pushout

/-!
# Pushout squares of tensor powers of an algebra

Let `A` be a commutative algebra over a commutative ring `k`.  The homomorphism from `A ⊗[k] A` to
a tensor power of `A` given by the two outer factors occurs in two pushout squares of commutative
rings: adjoining a first factor is the base change along the second inclusion `A → A ⊗[k] A`, and
for homomorphisms `φ : A → B` and `ψ : A → C` the base change of $A^{\otimes_k (n + 2)}$ along
`φ ⊗ ψ` is $B \otimes_k A^{\otimes_k n} \otimes_k C$.

## Main definitions

* `TensorPower.tail`: $w \mapsto 1 \otimes w$.
* `TensorPower.outerAlgEquiv`: $(A \otimes_k A^{\otimes_k n}) \otimes_k A \cong
  A^{\otimes_k (n + 2)}$.
* `TensorPower.outerInclusion`: the homomorphism $B \otimes_k C \to (B \otimes_k W) \otimes_k C$.

## Main results

* `TensorPower.isPushout_outerFactors_tail`, `TensorPower.isPushout_outerFactors_map`: the two
  pushout squares.

## Tags

tensor power, pushout, bar resolution
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace TensorPower

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (n : ℕ)

/-! ### Adjoining a first factor -/

/-- The homomorphism $A^{\otimes_k n} \to A^{\otimes_k (n + 1)}$, $w \mapsto 1 \otimes w$. -/
def tail : ⨂[k]^n A →ₐ[k] ⨂[k]^(n + 1) A :=
  (consAlgEquiv k A n).toAlgHom.comp Algebra.TensorProduct.includeRight

/-- The homomorphism $A^{\otimes_k n} \to A^{\otimes_k (n + 1)}$ sends $w$ to the element that
corresponds to $1 \otimes w$ under $A \otimes_k A^{\otimes_k n} \cong A^{\otimes_k (n + 1)}$. -/
lemma tail_apply (w : ⨂[k]^n A) : tail k A n w = consAlgEquiv k A n (1 ⊗ₜ[k] w) :=
  rfl

/-- The product of `1 ⊗ w` with the element `a` in the first factor is `a ⊗ w`. -/
lemma outerFactors_tmul_one_mul_tail (a : A) (w : ⨂[k]^n A) :
    outerFactors k A n (a ⊗ₜ[k] 1) * tail k A n w = consAlgEquiv k A n (a ⊗ₜ[k] w) := by
  rw [tail_apply, outerFactors_tmul_one_mul_consAlgEquiv, Algebra.TensorProduct.tmul_mul_tmul,
    _root_.mul_one, _root_.one_mul]

private lemma outerFactors_succ_tmul (a b : A) :
    outerFactors k A (n + 1) (a ⊗ₜ[k] b) =
      consAlgEquiv k A (n + 1) (a ⊗ₜ[k] outerFactors k A n (1 ⊗ₜ[k] b)) := by
  have h := outerFactors_one_tmul_mul_consAlgEquiv k A n b (a ⊗ₜ[k] 1)
  have h' := outerFactors_tmul_one_mul_tail k A (n + 1) a 1
  rw [map_one, _root_.mul_one] at h'
  rw [← h', ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    _root_.one_mul, _root_.mul_one, _root_.mul_one] at h
  exact h

/-- Adjoining a first factor to a tensor power of `A` is the base change along the second
inclusion `A → A ⊗[k] A`: the square with sides the last factor `A → A^{⊗(n + 1)}`, the second
inclusion, `w ↦ 1 ⊗ w` and the outer factors `A ⊗[k] A → A^{⊗(n + 2)}` is a pushout. -/
theorem isPushout_outerFactors_tail :
    IsPushout
      (CommRingCat.ofHom ((outerFactors k A n).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom)
      (CommRingCat.ofHom (tail k A (n + 1)).toRingHom)
      (CommRingCat.ofHom (outerFactors k A (n + 1)).toRingHom) :=
  (CommRingCat.isPushout_includeRight_map k A
    ((outerFactors k A n).comp Algebra.TensorProduct.includeRight)).flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (consAlgEquiv k A (n + 1)).toRingEquiv.toCommRingCatIso
      (by ext; simp) (by simp) (by ext; simp [tail_apply])
      (by
        refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        induction x using TensorProduct.inductionOn with
        | tmul a b => exact (outerFactors_succ_tmul k A n a b).symm
        | add x y hx hy => rw [map_add, map_add, hx, hy])

/-! ### Base change of the outer factors -/

/-- Splitting off the two outer factors,
$(A \otimes_k A^{\otimes_k n}) \otimes_k A \cong A^{\otimes_k (n + 2)}$, as `k`-algebras. -/
def outerAlgEquiv : (A ⊗[k] ⨂[k]^n A) ⊗[k] A ≃ₐ[k] ⨂[k]^(n + 2) A :=
  (Algebra.TensorProduct.congr (consAlgEquiv k A n) .refl).trans (snocAlgEquiv k A (n + 1))

/-- The isomorphism $(A \otimes_k A^{\otimes_k n}) \otimes_k A \cong A^{\otimes_k (n + 2)}$ sends
$(a \otimes (v_1 \otimes \dots \otimes v_n)) \otimes b$ to
$a \otimes v_1 \otimes \dots \otimes v_n \otimes b$. -/
@[simp]
lemma outerAlgEquiv_tmul_tprod_tmul (a b : A) (v : Fin n → A) :
    outerAlgEquiv k A n ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] b) =
      PiTensorProduct.tprod k
        (Fin.snoc (Fin.cons a v : Fin (n + 1) → A) b : Fin (n + 2) → A) := by
  simp [outerAlgEquiv]

variable (B C W : Type u) [CommRing B] [CommRing C] [CommRing W]
  [Algebra k B] [Algebra k C] [Algebra k W]

/-- The homomorphism $B \otimes_k C \to (B \otimes_k W) \otimes_k C$, $b \otimes c \mapsto
(b \otimes 1) \otimes c$, given by the two outer factors. -/
def outerInclusion : B ⊗[k] C →ₐ[k] (B ⊗[k] W) ⊗[k] C :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k C)

/-- The homomorphism $B \otimes_k C \to (B \otimes_k W) \otimes_k C$ given by the two outer factors
sends $b \otimes c$ to $(b \otimes 1) \otimes c$. -/
@[simp]
lemma outerInclusion_tmul (b : B) (c : C) :
    outerInclusion k B C W (b ⊗ₜ[k] c) = (b ⊗ₜ[k] 1) ⊗ₜ[k] c :=
  rfl

/-- Moving the middle factor to the end, $(B \otimes_k C) \otimes_k W \cong
(B \otimes_k W) \otimes_k C$, as `k`-algebras. -/
def rightCommAlgEquiv : (B ⊗[k] C) ⊗[k] W ≃ₐ[k] (B ⊗[k] W) ⊗[k] C :=
  Algebra.TensorProduct.algEquivOfLinearEquivTripleTensorProduct
    (TensorProduct.rightComm k B C W) (fun _ _ _ _ _ _ ↦ by simp)
    (by simp [Algebra.TensorProduct.one_def])

/-- The isomorphism $(B \otimes_k C) \otimes_k W \cong (B \otimes_k W) \otimes_k C$ sends
$(b \otimes c) \otimes w$ to $(b \otimes w) \otimes c$. -/
@[simp]
lemma rightCommAlgEquiv_tmul (b : B) (c : C) (w : W) :
    rightCommAlgEquiv k B C W ((b ⊗ₜ[k] c) ⊗ₜ[k] w) = (b ⊗ₜ[k] w) ⊗ₜ[k] c :=
  TensorProduct.rightComm_tmul ..

/-- The isomorphism $(B \otimes_k C) \otimes_k W \cong (B \otimes_k W) \otimes_k C$ restricts, along
$x \mapsto x \otimes 1$, to the homomorphism $B \otimes_k C \to (B \otimes_k W) \otimes_k C$ given
by the two outer factors. -/
lemma rightCommAlgEquiv_tmul_one (x : B ⊗[k] C) :
    rightCommAlgEquiv k B C W (x ⊗ₜ[k] 1) = outerInclusion k B C W x := by
  induction x using TensorProduct.inductionOn with
  | tmul b c => rw [rightCommAlgEquiv_tmul, outerInclusion_tmul]
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]

private lemma outerAlgEquiv_outerInclusion (x : A ⊗[k] A) :
    outerAlgEquiv k A n (outerInclusion k A A (⨂[k]^n A) x) = outerFactors k A (n + 1) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [outerInclusion_tmul, PiTensorProduct.one_def, outerAlgEquiv_tmul_tprod_tmul,
      outerFactors_tmul]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · simp
    · simp
    · rw [Fin.snoc_castSucc, Fin.cons_succ]
      simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable {k A B C}
variable (φ : A →ₐ[k] B) (ψ : A →ₐ[k] C)

private lemma rightCommAlgEquiv_map (x : (A ⊗[k] A) ⊗[k] W) :
    rightCommAlgEquiv k B C W (Algebra.TensorProduct.map (Algebra.TensorProduct.map φ ψ)
        (AlgHom.id k W) x) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map φ (AlgHom.id k W)) ψ
        (rightCommAlgEquiv k A A W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x w =>
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change of $(A \otimes_k W) \otimes_k A$ along `φ ⊗ ψ : A ⊗[k] A → B ⊗[k] C` is
$(B \otimes_k W) \otimes_k C$: a pushout square of commutative rings. -/
theorem isPushout_outerInclusion_map :
    IsPushout (CommRingCat.ofHom (outerInclusion k A A W).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map φ ψ).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map φ (AlgHom.id k W)) ψ).toRingHom)
      (CommRingCat.ofHom (outerInclusion k B C W).toRingHom) :=
  (CommRingCat.isPushout_includeLeft_map k W (Algebra.TensorProduct.map φ ψ)).of_iso
    (Iso.refl _) (rightCommAlgEquiv k A A W).toRingEquiv.toCommRingCatIso (Iso.refl _)
    (rightCommAlgEquiv k B C W).toRingEquiv.toCommRingCatIso
    (CommRingCat.hom_ext (RingHom.ext fun x ↦ rightCommAlgEquiv_tmul_one k A A W x))
    (by simp)
    (CommRingCat.hom_ext (RingHom.ext fun x ↦ rightCommAlgEquiv_map W φ ψ x))
    (CommRingCat.hom_ext (RingHom.ext fun x ↦ rightCommAlgEquiv_tmul_one k B C W x))

/-- The homomorphism $A^{\otimes_k (n + 2)} \to (B \otimes_k A^{\otimes_k n}) \otimes_k C$ that
applies `φ` to the first factor and `ψ` to the last. -/
def mapOuter : ⨂[k]^(n + 2) A →ₐ[k] (B ⊗[k] ⨂[k]^n A) ⊗[k] C :=
  (Algebra.TensorProduct.map (Algebra.TensorProduct.map φ (AlgHom.id k _)) ψ).comp
    (outerAlgEquiv k A n).symm.toAlgHom

/-- The homomorphism $A^{\otimes_k (n + 2)} \to (B \otimes_k A^{\otimes_k n}) \otimes_k C$ given by
$\varphi \colon A \to B$ and $\psi \colon A \to C$ sends
$a \otimes v_1 \otimes \dots \otimes v_n \otimes b$ to $(\varphi(a) \otimes (v_1 \otimes \dots
\otimes v_n)) \otimes \psi(b)$. -/
@[simp]
lemma mapOuter_tprod (a b : A) (v : Fin n → A) :
    mapOuter n φ ψ (PiTensorProduct.tprod k
        (Fin.snoc (Fin.cons a v : Fin (n + 1) → A) b : Fin (n + 2) → A)) =
      (φ a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] ψ b := by
  rw [← outerAlgEquiv_tmul_tprod_tmul]
  exact (congrArg (Algebra.TensorProduct.map (Algebra.TensorProduct.map φ (AlgHom.id k _)) ψ)
    ((outerAlgEquiv k A n).symm_apply_apply
      ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] b))).trans (by simp)

/-- The base change of $A^{\otimes_k (n + 2)}$ along `φ ⊗ ψ : A ⊗[k] A → B ⊗[k] C`, for `A ⊗[k] A`
acting on the two outer factors, is $(B \otimes_k A^{\otimes_k n}) \otimes_k C$: a pushout square
of commutative rings. -/
theorem isPushout_outerFactors_map :
    IsPushout (CommRingCat.ofHom (outerFactors k A (n + 1)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map φ ψ).toRingHom)
      (CommRingCat.ofHom (mapOuter n φ ψ).toRingHom)
      (CommRingCat.ofHom (outerInclusion k B C (⨂[k]^n A)).toRingHom) :=
  (isPushout_outerInclusion_map (⨂[k]^n A) φ ψ).of_iso (Iso.refl _)
    (outerAlgEquiv k A n).toRingEquiv.toCommRingCatIso (Iso.refl _) (Iso.refl _)
    (CommRingCat.hom_ext (RingHom.ext fun x ↦ outerAlgEquiv_outerInclusion k A n x))
    (by simp)
    (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (congrArg (Algebra.TensorProduct.map (Algebra.TensorProduct.map φ (AlgHom.id k _)) ψ)
        ((outerAlgEquiv k A n).symm_apply_apply x)).symm))
    (by simp)

end TensorPower
