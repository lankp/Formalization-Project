/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The complex of linear maps out of a sequence of modules

For a sequence of linear maps $\cdots \to X_2 \to X_1 \to X_0$ and a module $K$, the differential
and the coboundaries of the complex $\operatorname{Hom}(X, K)$.

## Main definitions

* `Module.homSeqD`: the differential
  $\operatorname{Hom}(X_n, K) \to \operatorname{Hom}(X_{n+1}, K)$.
* `Module.homSeqCoboundaries`: the coboundaries of degree `n`.
* `Module.homSeqCohomology`: the cohomology of degree `n`.

## Tags

linear map, cochain complex
-/

@[expose] public section

namespace Module

variable {R : Type*} [CommRing R] (X : ℕ → Type*) [∀ n, AddCommGroup (X n)]
  [∀ n, Module R (X n)] (d : ∀ n, X (n + 1) →ₗ[R] X n) (K : Type*) [AddCommGroup K] [Module R K]

/-- The differential $\operatorname{Hom}(X_n, K) \to \operatorname{Hom}(X_{n+1}, K)$ of the complex
$\operatorname{Hom}(X, K)$: composition with `d n`. -/
def homSeqD (n : ℕ) : (X n →ₗ[R] K) →ₗ[R] (X (n + 1) →ₗ[R] K) :=
  LinearMap.lcomp R K (d n)

/-- The differential of degree `n` of the complex $\operatorname{Hom}(X, K)$ sends a linear map
$\varphi \colon X_n \to K$ to $\varphi \circ d_n$. -/
@[simp]
theorem homSeqD_apply (n : ℕ) (φ : X n →ₗ[R] K) : homSeqD X d K n φ = φ ∘ₗ d n := rfl

/-- The coboundaries of degree `n` of the complex $\operatorname{Hom}(X, K)$. -/
def homSeqCoboundaries : ∀ n : ℕ, Submodule R (X n →ₗ[R] K)
  | 0 => ⊥
  | n + 1 => LinearMap.range (homSeqD X d K n)

/-- The complex $\operatorname{Hom}(X, K)$ has no nonzero coboundary in degree `0`. -/
@[simp]
theorem homSeqCoboundaries_zero : homSeqCoboundaries X d K 0 = ⊥ := rfl

/-- The coboundaries of degree `n + 1` of the complex $\operatorname{Hom}(X, K)$ are the image of
the differential of degree `n`. -/
@[simp]
theorem homSeqCoboundaries_succ (n : ℕ) :
    homSeqCoboundaries X d K (n + 1) = LinearMap.range (homSeqD X d K n) := rfl

/-- The cohomology of degree `n` of the complex $\operatorname{Hom}(X, K)$: the cocycles modulo the
coboundaries.  It is an abbreviation, so that statements about it are statements about this
quotient of the module of cocycles. -/
abbrev homSeqCohomology (n : ℕ) : Type _ :=
  LinearMap.ker (homSeqD X d K n) ⧸
    (homSeqCoboundaries X d K n).comap (LinearMap.ker (homSeqD X d K n)).subtype

end Module
