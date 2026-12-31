/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleDescent/InvertibleInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic

/-!
# Invertible modules and finite locally free modules of rank one

## Main results

* `DCAG.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one`: on a scheme, a sheaf of
  modules is invertible if and only if it is finite locally free of rank one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u w

namespace DCAG.ModuleDescent

/-- A module finite locally free of some rank over `X.ringCatSheaf` is so over the structure sheaf
of the ringed space. -/
private theorem isFiniteLocallyFreeOfRank_structureSheaf (X : Scheme.{u}) (L : X.Modules)
    (hL : SheafOfModules.IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) L 1) :
    SheafOfModules.IsFiniteLocallyFreeOfRank
      (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
        X.ringCatSheaf.property) L 1 := hL

/-- A finite locally free module of rank one on a scheme is invertible. -/
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one (X : Scheme.{u}) (L : X.Modules)
    (hL : SheafOfModules.IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) L 1) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
  have := isFiniteLocallyFreeOfRank_structureSheaf X L hL
  DCAG.SheafDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one
    X.sheaf.obj X.ringCatSheaf.property L

/-- An invertible module on a scheme is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible (X : Scheme.{u}) (L : X.Modules)
    (hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L) :
    SheafOfModules.IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) L 1 :=
  have : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hL
  DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X L

/-- On a scheme, a sheaf of modules is invertible if and only if it is finite locally free of rank
one. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one (X : Scheme.{u}) (L : X.Modules) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L ↔
      SheafOfModules.IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) L 1 :=
  ⟨isFiniteLocallyFreeOfRank_one_of_isInvertible X L,
    isInvertible_of_isFiniteLocallyFreeOfRank_one X L⟩

end DCAG.ModuleDescent
