/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional

/-!
# Invertible modules are exactly the locally free modules of rank one, for local stalks

Let `(X, 𝒪_X)` be a ringed space all of whose stalks `𝒪_{X, x}` are local rings. This file puts
the two halves of [Stacks, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M) together: a sheaf
of `𝒪_X`-modules is invertible if and only if it is finite locally free of rank one.

The forward implication is
`DCAG.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible`, which is where
the local-ring hypothesis is used, and the converse is
`DCAG.SheafOfModules.Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one`, which needs
no hypothesis on the stalks at all.

## Main results

* `DCAG.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one`: the equivalence, for the
  `DCAG` spelling of invertibility.
* `DCAG.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one_algebraicGeometry`: the
  same equivalence for the `AlgebraicGeometry` spelling, transported along
  `DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry`.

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
invertible exactly when it is finite locally free of rank one. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one :
    IsInvertible X.presheaf (structureSheafRing X).property L ↔
      Invertible.IsFiniteLocallyFreeOfRank (R := structureSheafRing X) L 1 :=
  ⟨fun h => have := h; Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible L, fun h => by
    have h' : Invertible.IsFiniteLocallyFreeOfRank
        (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
          (structureSheafRing X).property) L 1 := h
    exact Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one L⟩

/-- On a ringed space all of whose stalks are local rings, a sheaf of `𝒪_X`-modules is invertible
in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible` exactly when it is finite locally
free of rank one. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one_algebraicGeometry :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
        (structureSheafRing X).property L ↔
      Invertible.IsFiniteLocallyFreeOfRank (R := structureSheafRing X) L 1 :=
  (isInvertible_iff_algebraicGeometry X.presheaf (structureSheafRing X).property L).symm.trans
    (isInvertible_iff_isFiniteLocallyFreeOfRank_one L)

end DCAG.SheafOfModules

end
