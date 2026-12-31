/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The graph of a morphism over a base

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.graphSection`: the graph.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S U Y : Scheme.{u}} (φ : U ⟶ Y) (b : Y ⟶ S) {a : U ⟶ S} (w : φ ≫ b = a)

/-- The graph $(\operatorname{id}, \phi) \colon U \to U \times_S Y$ of a morphism over $S$. -/
noncomputable def graphSection : U ⟶ pullback a b :=
  pullback.lift (𝟙 U) φ (by simp [w])

end AlgebraicGeometry.Scheme.Hom
