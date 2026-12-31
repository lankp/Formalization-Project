/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/SectionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap

/-!
# The sheaf of meromorphic functions as a sheaf of rings

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.ringCatSheaf`: the structure sheaf, the sheaf of
  meromorphic functions and the map between them, with values in `RingCat`.

## References

* [Stacks Project, Tag 02OY](https://stacks.math.columbia.edu/tag/02OY)
* [Stacks Project, Tag 02OT](https://stacks.math.columbia.edu/tag/02OT)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace LocallyRingedSpace

/-- The structure sheaf of a locally ringed space as a sheaf of `RingCat`-valued rings; this
is the form over which sheaves of modules on the space are taken. -/
noncomputable abbrev ringCatSheaf (Z : LocallyRingedSpace.{u}) :
    Sheaf (Opens.grothendieckTopology Z.toPresheafedSpace) RingCat.{u} :=
  DCAG.Sheaves.Differentials.ringSheaf (C := Opens Z.toPresheafedSpace)
    (J := Opens.grothendieckTopology Z.toPresheafedSpace) Z.sheaf

end LocallyRingedSpace

end AlgebraicGeometry
