/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Basic

/-!
# The local rings at the points of the graph

## Main definitions

* `DCAG.FieldKernels.graphStalkEquivFst`, `DCAG.FieldKernels.graphStalkEquivSnd`:
  the isomorphisms from the local rings of $Y_1$ and $Y_2$ at the projections of $\gamma(u)$ to
  that of $U$ at $u$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace DCAG.FieldKernels

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

section Stalks

variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

/-- The isomorphism from the local ring of $Y_1$ at the first projection of $\gamma(u)$ to that of
$U$ at $u$. -/
def graphStalkEquivFst :
    Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w u)) ≃+* U.presheaf.stalk u :=
  (asIso ((pullback.fst f₁ f₂).stalkMap (graphMap w u) ≫
    (graphMap w).stalkMap u)).commRingCatIsoToRingEquiv

/-- The isomorphism from the local ring of $Y_2$ at the second projection of $\gamma(u)$ to that of
$U$ at $u$. -/
def graphStalkEquivSnd :
    Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w u)) ≃+* U.presheaf.stalk u :=
  (asIso ((pullback.snd f₁ f₂).stalkMap (graphMap w u) ≫
    (graphMap w).stalkMap u)).commRingCatIsoToRingEquiv

end Stalks

end DCAG.FieldKernels
