/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy

/-!
# Differential forms of a subring of a field

## Main definitions

* `KaehlerDifferential.integralForms`: this submodule.
-/

@[expose] public section

universe u v

namespace KaehlerDifferential

variable (k R K : Type u) [CommRing k] [CommRing R] [Algebra k R] [Field K] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] (d : ℕ)

/-- The image of the differential forms `Ω^d_{R/k}` in `Ω^d_{K/k}`, for a ring homomorphism from `R`
to a field `K`. -/
noncomputable def integralForms : Submodule R (⋀[K]^d Ω[K⁄k]) :=
  LinearMap.range (mapExteriorPower k R K d)

end KaehlerDifferential
