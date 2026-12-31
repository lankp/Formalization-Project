/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/KummerTheory/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# The structure sheaf as an invertible sheaf of modules

## Main definitions

* `AlgebraicGeometry.ringSheaf`: the structure sheaf of a scheme, as a sheaf of rings.

## Main results

* `AlgebraicGeometry.isInvertible_unit`: the structure sheaf is invertible as a module over itself.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory
open DCAG.SheafOfModules (IsInvertible)

universe u

namespace AlgebraicGeometry

/-- The structure presheaf of a scheme is a sheaf of rings. -/
theorem ringSheafCond (S : Scheme.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥S) (DCAG.ringPresheaf S.presheaf) :=
  S.ringCatSheaf.2

/-- The structure sheaf of a scheme, as a sheaf of rings.  It is `S.ringCatSheaf` by unfolding. -/
abbrev ringSheaf (S : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology ↥S) RingCat.{u} :=
  DCAG.SheafOfModules.TensorSheafification.structureSheaf S.presheaf (ringSheafCond S)

/-- The structure sheaf of a scheme is invertible as a module over itself. -/
instance isInvertible_unit (S : Scheme.{u}) :
    IsInvertible S.presheaf (ringSheafCond S) (SheafOfModules.unit (ringSheaf S)) :=
  have : ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
    fun U ↦ inferInstanceAs (IsMulCommutative (S.presheaf.obj U))
  DCAG.SheafOfModules.isInvertible_unit _ _

end AlgebraicGeometry

