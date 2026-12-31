/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Restriction of functions along a morphism from the spectrum of a ring

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.appSpec`: for a morphism `j` from $\mathrm{Spec}(A)$ to `X` and an
  open subscheme `W` that contains its image, the homomorphism from $Γ(X, W)$ to `A`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {A : CommRingCat.{u}}

/-- For a morphism `j` from $\mathrm{Spec}(A)$ to `X` and an open subscheme `W` of `X` that contains
the image of `j`, the pullback of functions from `W` to $\mathrm{Spec}(A)$, with values in `A`. -/
noncomputable def appSpec (j : Spec A ⟶ X) (W : X.Opens) (h : ⊤ ≤ j ⁻¹ᵁ W) : Γ(X, W) ⟶ A :=
  j.appLE W ⊤ h ≫ (ΓSpecIso A).hom

end AlgebraicGeometry.Scheme.Hom
