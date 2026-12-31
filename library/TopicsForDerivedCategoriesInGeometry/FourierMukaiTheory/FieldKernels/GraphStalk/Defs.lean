/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The graph of a pair of morphisms

## Main definitions

* `DCAG.FieldKernels.graphMap`: the morphism $\gamma$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace DCAG.FieldKernels

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

/-- The graph $(i, \phi) \colon U \to Y_1 \times_S Y_2$. -/
def graphMap : U ⟶ pullback f₁ f₂ := pullback.lift i φ w.symm

end DCAG.FieldKernels
