/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Mates.Monoidal
import FourierMukai.RelativelyPerfect.Bounded

/-!
# The structure sheaf is relatively perfect over a flat morphism

For a flat morphism `f : Y ⟶ X` of algebraic spaces, `𝒪_Y` is `f`-perfect.

## Main results

* `RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_structureObj_of_isFlatHom`: `𝒪_Y` is
  `f`-perfect for `f` flat.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space MonoidalCategory

namespace RelativeFM.Spaces.RelPerfect

open RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`𝒪_Y` is `f`-perfect for `f` flat**: `𝒪_Y ⊗^L Lf^*A ≅ Lf^*A`, and flat pullback preserves
`D^b_qc` (`RelPerfect.dbqc_pull_of_isFlat`, Stacks 08F4). -/
theorem isRelativelyPerfect_structureObj_of_isFlatHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) : IsRelativelyPerfect f (Kernels.structureObj Y) := by
  let := Mates.monoidalD Y
  exact ⟨Kernels.Dqc_structureObj Y, fun A hA ↦
    Perfectness.dbqc_of_iso (λ_ ((pull f).obj A)).symm (dbqc_pull_of_isFlat f hf hA)⟩

end RelativeFM.Spaces.RelPerfect
