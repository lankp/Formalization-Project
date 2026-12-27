/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.Monoidal
public import FourierMukai.RelativelyPerfect.Bounded

/-!
# The structure sheaf is relatively perfect over a flat morphism

For a flat morphism `f : Y ⟶ X` of algebraic spaces, `𝒪_Y` is `f`-perfect.

## Main results

* `FourierMukai.RelativelyPerfect.isRelativelyPerfect_structureObj_of_isFlatHom`: `𝒪_Y` is
  `f`-perfect for `f` flat.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 08F4.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space MonoidalCategory

namespace FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`𝒪_Y` is `f`-perfect for `f` flat**: `𝒪_Y ⊗^L Lf^*A ≅ Lf^*A`, and flat pullback preserves
`D^b_qc` (`RelativelyPerfect.dbqc_pull_of_isFlat`, Stacks 08F4). -/
theorem isRelativelyPerfect_structureObj_of_isFlatHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) : IsRelativelyPerfect f (IntegralTransform.structureObj Y) := by
  let := Mates.monoidalD Y
  exact isRelativelyPerfect_iff.2 ⟨IntegralTransform.Dqc_structureObj Y, fun A hA ↦
    Perfectness.dbqc_of_iso (λ_ ((pull f).obj A)).symm (dbqc_pull_of_isFlat f hf hA)⟩

end FourierMukai.RelativelyPerfect
