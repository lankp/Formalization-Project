/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.LinearAlgebra.Prod

/-!
# Products of semilinear maps

The product $f \times g \colon M \times M_2 \to M_3 \times M_4$ of two maps semilinear over the
same ring homomorphism.  Mathlib's `LinearMap.prodMap` is the linear case.

## Main definitions

* `LinearMap.prodMapₛₗ`: the product of two semilinear maps.

## Tags

semilinear map, product
-/

namespace LinearMap

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {M M₂ M₃ M₄ : Type*}
  [AddCommMonoid M] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄] [Module R M]
  [Module R M₂] [Module S M₃] [Module S M₄]

/-- `Prod.map` of two maps semilinear over the same ring homomorphism. -/
@[simps]
def prodMapₛₗ (f : M →ₛₗ[σ] M₃) (g : M₂ →ₛₗ[σ] M₄) : M × M₂ →ₛₗ[σ] M₃ × M₄ where
  toFun p := (f p.1, g p.2)
  map_add' p q := by simp
  map_smul' c p := by simp

end LinearMap
