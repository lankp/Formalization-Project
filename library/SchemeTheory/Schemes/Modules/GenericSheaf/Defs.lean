/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# The constant sheaf of a vector space over the function field

## Main definitions

* `AlgebraicGeometry.Scheme.genericSheaf`: this module.
* `AlgebraicGeometry.Scheme.genericSection`: the section given by an element of `V`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

variable (Z : Scheme.{u}) [IsIntegral Z] (V : Type u) [AddCommGroup V] [Module Z.functionField V]

/-- The constant sheaf on `Z` with value a vector space `V` over the function field, as a module
over the structure sheaf. -/
noncomputable def genericSheaf : Z.Modules :=
  (Modules.pushforward (Z.fromSpecStalk (genericPoint Z))).obj
    (tilde (ModuleCat.of Z.functionField V))

/-- The section of the constant sheaf `V` over `U` given by an element of `V`. -/
noncomputable def genericSection (U : Z.Opens) : V →+ Γ(genericSheaf Z V, U) :=
  (tilde.toOpen (ModuleCat.of Z.functionField V)
    (Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ U)).hom.toAddMonoidHom

end AlgebraicGeometry.Scheme
