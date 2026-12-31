/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.Varieties.FunctionField.AffineChart.Basic

/-!
# The homomorphism from the ring of an affine chart to the function field

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.toFunctionField`: the homomorphism from `A` to the function field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {A : CommRingCat.{u}}
variable [IsIntegral X] [Nontrivial A] (j : Spec A ⟶ X) [IsOpenImmersion j]

/-- For an open immersion of $\mathrm{Spec}(A)$ into an integral scheme `X`, the homomorphism from
`A` to the function field of `X`. -/
noncomputable def toFunctionField : A →+* X.functionField :=
  (inv (j.appSpec j.opensRange j.top_le_preimage_opensRange) ≫
    X.germToFunctionField j.opensRange).hom

end AlgebraicGeometry.Scheme.Hom
