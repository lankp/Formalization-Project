/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Pushout squares of tensor products of algebras

For a homomorphism `φ : A → B` of commutative `k`-algebras and a commutative `k`-algebra `T`,
the squares

```
A ⟶ A ⊗[k] T        A ⟶ T ⊗[k] A
↓       ↓            ↓       ↓
B ⟶ B ⊗[k] T        B ⟶ T ⊗[k] B
```

are pushouts in the category of commutative rings, by pasting Mathlib's
`CommRingCat.isPushout_tensorProduct`.

## Main results

* `CommRingCat.isPushout_includeLeft_map`, `CommRingCat.isPushout_includeRight_map`.
-/

public section

open CategoryTheory

open scoped TensorProduct

universe u

namespace CommRingCat

variable (k : Type u) {A B : Type u} (T : Type u) [CommRing k] [CommRing A] [CommRing B]
  [CommRing T] [Algebra k A] [Algebra k B] [Algebra k T] (φ : A →ₐ[k] B)

/-- For a homomorphism `φ : A → B` of `k`-algebras and a `k`-algebra `T`, the square with sides
`A → A ⊗[k] T`, `φ`, `φ ⊗ T` and `B → B ⊗[k] T` is a pushout of commutative rings. -/
lemma isPushout_includeLeft_map :
    IsPushout (ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] T))
      (ofHom φ.toRingHom)
      (ofHom (Algebra.TensorProduct.map φ (AlgHom.id k T)).toRingHom)
      (ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] T)) := by
  have e : ofHom (algebraMap k B) = ofHom (algebraMap k A) ≫ ofHom φ.toRingHom := by
    ext x
    exact (φ.commutes x).symm
  have e' : ofHom (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := T)).toRingHom =
      ofHom (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := T)).toRingHom ≫
        ofHom (Algebra.TensorProduct.map φ (AlgHom.id k T)).toRingHom := by
    ext x
    simp
  have t := isPushout_tensorProduct k B T
  rw [e, e'] at t
  refine (t.of_left ?_ (isPushout_tensorProduct k A T)).flip
  ext x
  simp

/-- For a homomorphism `φ : A → B` of `k`-algebras and a `k`-algebra `T`, the square with sides
`A → T ⊗[k] A`, `φ`, `T ⊗ φ` and `B → T ⊗[k] B` is a pushout of commutative rings. -/
lemma isPushout_includeRight_map :
    IsPushout (ofHom (Algebra.TensorProduct.includeRight (R := k) (A := T) (B := A)).toRingHom)
      (ofHom φ.toRingHom)
      (ofHom (Algebra.TensorProduct.map (AlgHom.id k T) φ).toRingHom)
      (ofHom (Algebra.TensorProduct.includeRight (R := k) (A := T) (B := B)).toRingHom) := by
  have e : ofHom (algebraMap k B) = ofHom (algebraMap k A) ≫ ofHom φ.toRingHom := by
    ext x
    exact (φ.commutes x).symm
  have e' : ofHom (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[k] B) =
      ofHom (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[k] A) ≫
        ofHom (Algebra.TensorProduct.map (AlgHom.id k T) φ).toRingHom := by
    ext x
    simp
  have t := (isPushout_tensorProduct k T B).flip
  rw [e, e'] at t
  refine (t.of_left ?_ (isPushout_tensorProduct k T A).flip).flip
  ext x
  simp

end CommRingCat
