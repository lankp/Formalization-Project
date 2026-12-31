/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FromSpecImageTop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The image of `Spec Γ(X, U)` in `X`

## Main results

* `AlgebraicGeometry.IsAffineOpen.fromSpec_image_top`: the image of `Spec Γ(X, U) ⟶ X` is `U`, for
  an affine open `U`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.IsAffineOpen

/-- The image of `Spec Γ(X, U)` under the canonical morphism to `X` is the affine open `U`. -/
public theorem fromSpec_image_top {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
  (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec

end AlgebraicGeometry.IsAffineOpen

end
