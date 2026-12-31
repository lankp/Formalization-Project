/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# The points over which a closed subset has finite fibre

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.finiteFibreLocus`: the set of the points $y$ of $Y$ such that
  $S \cap f^{-1}(y)$ is finite.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The set of the points $y$ of $Y$ such that $S \cap f^{-1}(y)$ is finite. -/
def finiteFibreLocus (S : Set X) : Set Y := {y | (S ∩ f ⁻¹' {y}).Finite}

end AlgebraicGeometry.Scheme.Hom
