/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/BaseChangeSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Commutative squares of schemes as squares of ringed spaces

## Main results

* `DCAG.Modules.toShHom_comm`: a commutative square of schemes is a commutative square of ringed
  spaces.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Prod

universe u

/-! ### The hexagon for schemes -/

namespace DCAG.Modules

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- A commutative square of schemes is a commutative square of ringed spaces. -/
theorem toShHom_comm (w : g' ≫ f = f' ≫ g) :
    g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom :=
  congrArg (fun h : X' ⟶ S ↦ h.toLRSHom.toShHom) w

end DCAG.Modules

end
