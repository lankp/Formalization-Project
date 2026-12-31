/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleSplitting/KernelRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf

/-!
# Invertible modules have rank one

## Main results

* `DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible`: an invertible
  module on a scheme is finite locally free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveBundleSplitting

/-- An invertible module on a scheme is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible {P : Scheme.{u}} (L : P.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
  (DCAG.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one P L).mp hL

end DCAG.ProjectiveBundleSplitting

end
