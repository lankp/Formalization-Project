/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/OfSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The ringed space of a sheaf of commutative rings

## Main definitions

* `AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf`: the ringed space given by a space and a
  sheaf of commutative rings on it.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}

/-- The ringed space with underlying space `X` and structure sheaf `R`. -/
@[ega "0 4.1.1"]
def ringedSpaceOfSheaf
    (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u}) :
    AlgebraicGeometry.RingedSpace.{u, u} where
  carrier := X
  presheaf := R.obj
  IsSheaf := R.property

end AlgebraicGeometry.SheafOfModules
