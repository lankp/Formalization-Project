/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Homomorphisms from the integral closure, evaluated at `1`

## Main definitions

* `integralClosure.evalOne`: the map $f \mapsto f(1)$.
-/

@[expose] public section

namespace integralClosure

variable {R : Type*} [CommRing R] {ω : Type*} [AddCommGroup ω] [Module R ω]
  {K : Type*} [Field K] [Algebra R K] {W : Type*} [AddCommGroup W] [Module R W]

variable (K) in
/-- The evaluation `Hom_R(R', ω) → W`, `h ↦ l (h 1)`, for `R'` the integral closure of `R` in `K`
and `l : ω → W` linear. -/
def evalOne (l : ω →ₗ[R] W) : (integralClosure R K →ₗ[R] ω) →ₗ[R] W :=
  l ∘ₗ LinearMap.applyₗ 1

end integralClosure
