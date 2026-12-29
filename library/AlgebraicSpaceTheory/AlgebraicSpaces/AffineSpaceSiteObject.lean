/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineSpaceSiteObject

/-!
# Affine space over an object of the big fppf site

Affine space `𝔸ⁿ_T` over an object `T` of the big fppf site, with its projection to `T`.

## Main results

* `AlgebraicGeometry.BigFppfOver.flat_toScheme_map_affineSpaceProj`,
  `AlgebraicGeometry.BigFppfOver.locallyOfFinitePresentation_toScheme_map_affineSpaceProj`: the
  projection `𝔸ⁿ_T ⟶ T` is flat and locally of finite presentation.
-/

public section

universe u

namespace AlgebraicGeometry.BigFppfOver

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The projection `𝔸ⁿ_T ⟶ T` is flat. -/
theorem flat_toScheme_map_affineSpaceProj (n : ℕ) (T : BigFppfOver B S hS) :
    Flat ((toScheme B S hS).map (affineSpaceProj B S hS n T)) := by
  rw [toScheme_map_affineSpaceProj]
  exact inferInstanceAs
    (Flat (𝔸(ULift.{u} (Fin n); (toScheme B S hS).obj T) ↘ (toScheme B S hS).obj T))

/-- The projection `𝔸ⁿ_T ⟶ T` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_toScheme_map_affineSpaceProj (n : ℕ)
    (T : BigFppfOver B S hS) :
    LocallyOfFinitePresentation ((toScheme B S hS).map (affineSpaceProj B S hS n T)) := by
  rw [toScheme_map_affineSpaceProj]
  exact inferInstanceAs (LocallyOfFinitePresentation
    (𝔸(ULift.{u} (Fin n); (toScheme B S hS).obj T) ↘ (toScheme B S hS).obj T))

end AlgebraicGeometry.BigFppfOver
