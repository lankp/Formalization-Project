/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleRankOneIff/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic

/-!
# Invertible modules and locally free modules of rank one

## Main results

* `DCAG.InvertibleRankOneIff.isInvertible_of_isFiniteLocallyFreeOfRank_one`: a finite locally free
  module of rank one on a ringed space is invertible.
* `DCAG.InvertibleRankOneIff.isInvertible_iff_isFiniteLocallyFreeOfRank_one`: if the stalks of the
  structure sheaf are local rings, then a module is invertible if and only if it is finite locally
  free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.InvertibleRankOneIff

/-- A finite locally free module of rank one on a ringed space is invertible. -/
@[stacks 0B8M "locally free of rank one implies invertible", instance]
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one
    (X : RingedSpace.{u})
    (L : SheafOfModules.{u} (structureSheaf X.sheaf))
    [SheafOfModules.IsFiniteLocallyFreeOfRank (C := Opens X)
      (J := Opens.grothendieckTopology X) L 1] :
    SheafOfModules.IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property L := by
  have hL : SheafOfModules.IsFiniteLocallyFreeOfRank
      (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj (structureSheaf
        X.sheaf).property) L 1 :=
    inferInstanceAs (SheafOfModules.IsFiniteLocallyFreeOfRank
      (R := structureSheaf X.sheaf) L 1)
  exact DCAG.SheafDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one _ _ L

/-- If the stalks of the structure sheaf are local rings, then a module is invertible if and only if
it is finite locally free of rank one. -/
@[stacks 0B8M "characterization for local stalks"]
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one
    (X : RingedSpace.{u})
    (L : SheafOfModules.{u} (structureSheaf X.sheaf))
    [∀ x : X, IsLocalRing (X.presheaf.stalk x)] :
    SheafOfModules.IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property L ↔
      SheafOfModules.IsFiniteLocallyFreeOfRank (C := Opens X)
        (J := Opens.grothendieckTopology X) L 1 := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isInvertible_of_isFiniteLocallyFreeOfRank_one X L⟩
  have h' : SheafOfModules.IsInvertible X.presheaf (structureSheaf X.sheaf).property L := h
  exact DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible
    (X := X) (structureSheaf X.sheaf).property L

end DCAG.InvertibleRankOneIff

end
