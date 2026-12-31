/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFiniteType/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The stalks of a sheaf of modules of finite type on a scheme are finite

Let `M` be a sheaf of modules of finite type on a scheme `X`. Every stalk `M_x` is a finite module
over `𝒪_{X,x}`: local generators exist on an open neighbourhood of `x`, and their germs generate the
stalk. With free stalks this makes a locally free sheaf of finite type finite locally free
([Stacks, Tag 05P2], (3) implies (4)).

## Main results

* `DCAG.StalkFiniteType.finite_stalk`: the statement above.

## Implementation notes

`SheafOfModules.finite_stalk` has the statement for sheaves of modules over a sheaf of commutative
rings; the module structure on the stalk is the same.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.StalkFiniteType

variable {X : Scheme.{u}}

/-- **The stalk of a finite type sheaf of modules on a scheme is a finite module** over the
local ring at that point.

This is `SheafOfModules.finite_stalk` for the structure sheaf of the scheme. -/
theorem finite_stalk (M : X.Modules) [M.IsFiniteType] (x : X) :
    Module.Finite (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
  SheafOfModules.finite_stalk X.sheaf M x

end DCAG.StalkFiniteType

end
