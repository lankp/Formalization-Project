/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal

/-!
# Invertible sheaves of modules on a locally ringed space

## Main results

* `DCAG.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one`: on a ringed space with local
  stalks, a sheaf of modules is invertible if and only if it is finite locally free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/


@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))
  [∀ y : X.carrier, IsLocalRing (ringStalk X y)]

/-- On a ringed space all of whose stalks `𝒪_{X, x}` are local rings, a sheaf of `𝒪_X`-modules is
invertible if and only if it is finite locally free of rank one. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one :
    IsInvertible X.presheaf (structureSheafRing X).property L ↔
      Invertible.IsFiniteLocallyFreeOfRank (R := structureSheafRing X) L 1 :=
  ⟨fun h => have := h; Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible L, fun h => by
    have h' : Invertible.IsFiniteLocallyFreeOfRank
        (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
          (structureSheafRing X).property) L 1 := h
    exact Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one L⟩

/-- On a ringed space with local stalks, a sheaf of modules is invertible in the sense of
`AlgebraicGeometry.SheafOfModules` if and only if it is finite locally free of rank one. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one_algebraicGeometry :
    DCAG.SheafOfModules.IsInvertible X.presheaf
        (structureSheafRing X).property L ↔
      Invertible.IsFiniteLocallyFreeOfRank (R := structureSheafRing X) L 1 :=
  isInvertible_iff_isFiniteLocallyFreeOfRank_one L

end DCAG.SheafOfModules

end
