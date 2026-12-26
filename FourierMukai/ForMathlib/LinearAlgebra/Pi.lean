/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# The semilinear map of function modules induced by a ring homomorphism

A ring homomorphism $\sigma \colon R \to S$ induces the map $R^\iota \to S^\iota$,
$v \mapsto \sigma \circ v$, semilinear over $\sigma$.

## Main definitions

* `RingHom.compLeftₛₗ`: the map $v \mapsto \sigma \circ v$.

## Tags

semilinear map, function module
-/

@[expose] public section

namespace RingHom

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The map $R^\iota \to S^\iota$, $v \mapsto \sigma \circ v$, induced by a ring homomorphism
$\sigma \colon R \to S$; it is semilinear over $\sigma$. -/
@[simps]
def compLeftₛₗ (σ : R →+* S) (ι : Type*) : (ι → R) →ₛₗ[σ] (ι → S) where
  toFun v i := σ (v i)
  map_add' v w := by
    ext
    simp
  map_smul' c v := by
    ext
    simp

end RingHom

namespace Fin

variable (S : Type*) [Semiring S] (r : ℕ)

/-- Adding a last coordinate: the isomorphism $S^r \times S \cong S^{r+1}$. -/
def snocLinearEquiv : ((Fin r → S) × S) ≃ₗ[S] (Fin (r + 1) → S) where
  toFun p := Fin.snoc p.1 p.2
  invFun p := (Fin.init p, p (Fin.last r))
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
  left_inv p := by simp
  right_inv p := by simp

variable {r} in
/-- The $j$-th basis vector of $S^r$ goes to the $j$-th basis vector of $S^{r+1}$. -/
theorem snocLinearEquiv_single_zero (j : Fin r) :
    snocLinearEquiv S r (Pi.single j 1, 0) = Pi.single j.castSucc 1 := by
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [snocLinearEquiv, (Fin.castSucc_lt_last j).ne']
  · simp [snocLinearEquiv, Pi.single_apply]

/-- The vector $(0, 1)$ goes to the last basis vector. -/
theorem snocLinearEquiv_zero_one :
    snocLinearEquiv S r (0, 1) = Pi.single (Fin.last r) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [snocLinearEquiv]
  · simp [snocLinearEquiv, (Fin.castSucc_lt_last i).ne]

end Fin
