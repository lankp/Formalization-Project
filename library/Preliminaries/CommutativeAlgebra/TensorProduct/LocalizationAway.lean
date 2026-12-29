/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of a tensor product of algebras in both factors

## Main results

* `IsLocalization.Away.tensorProduct_map`: for elements $a \in A$ and $b \in B$ of two algebras
  over $k$, the ring $A_a \otimes_k B_b$ is the localization of $A \otimes_k B$ at $a \otimes b$.

## Tags

localization, tensor product
-/

public section

open TensorProduct

/-- Let $A$ and $B$ be algebras over a commutative ring $k$, $a \in A$ and $b \in B$.  If $A'$ is
the localization of $A$ away from $a$ and $B'$ the localization of $B$ away from $b$, then
$A' \otimes_k B'$ is the localization of $A \otimes_k B$ away from $a \otimes b$. -/
theorem IsLocalization.Away.tensorProduct_map {k A B A' B' : Type*} [CommRing k] [CommRing A]
    [CommRing B] [CommRing A'] [CommRing B'] [Algebra k A] [Algebra k B] [Algebra k A']
    [Algebra k B'] [Algebra A A'] [Algebra B B'] [IsScalarTower k A A'] [IsScalarTower k B B']
    (a : A) (b : B) [IsLocalization.Away a A'] [IsLocalization.Away b B'] :
    letI := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A')
      (IsScalarTower.toAlgHom k B B')).toRingHom.toAlgebra
    IsLocalization.Away (a ⊗ₜ[k] b) (A' ⊗[k] B') := by
  let : Algebra (A ⊗[k] B) (A' ⊗[k] B) := (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k A A') (AlgHom.id k B)).toRingHom.toAlgebra
  let : Algebra (A' ⊗[k] B) (A' ⊗[k] B') := (Algebra.TensorProduct.map
    (AlgHom.id k A') (IsScalarTower.toAlgHom k B B')).toRingHom.toAlgebra
  let : Algebra (A ⊗[k] B) (A' ⊗[k] B') := (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k A A') (IsScalarTower.toAlgHom k B B')).toRingHom.toAlgebra
  have : IsScalarTower (A ⊗[k] B) (A' ⊗[k] B) (A' ⊗[k] B') :=
    .of_algebraMap_eq fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have : IsScalarTower A (A ⊗[k] B) (A' ⊗[k] B) :=
    .of_algebraMap_eq fun x ↦ rfl
  have : IsScalarTower A' (A' ⊗[k] B) (A' ⊗[k] B') :=
    .of_algebraMap_eq fun x ↦ (congrArg (x ⊗ₜ[k] ·) (map_one (algebraMap B B'))).symm
  have h₁ : IsLocalization.Away (a ⊗ₜ[k] (1 : B)) (A' ⊗[k] B) := by
    have h := IsLocalization.tensorProduct_tensorProduct k B (Submonoid.powers a) A'
      (RingHom.ext fun y ↦ congrArg (· ⊗ₜ[k] y) (map_one (algebraMap A A')))
    rwa [Algebra.algebraMapSubmonoid_powers] at h
  have h₂ : IsLocalization.Away (algebraMap (A ⊗[k] B) (A' ⊗[k] B) (1 ⊗ₜ[k] b))
      (A' ⊗[k] B') := by
    have h := IsLocalization.tensorProduct_tensorProduct_right k A' (Submonoid.powers b) B'
      (RingHom.ext fun y ↦ rfl)
    rw [Submonoid.map_powers] at h
    rwa [show algebraMap (A ⊗[k] B) (A' ⊗[k] B) (1 ⊗ₜ[k] b) = 1 ⊗ₜ[k] b from
      congrArg (· ⊗ₜ[k] b) (map_one (algebraMap A A'))]
  have h := IsLocalization.Away.mul' (A' ⊗[k] B) (A' ⊗[k] B') (a ⊗ₜ[k] (1 : B)) (1 ⊗ₜ[k] b)
  rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
