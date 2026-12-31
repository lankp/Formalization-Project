/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleLocallyFree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Modules that are locally free of a fixed rank are finite locally free

## Main results

* `DCAG.InvertibleLocallyFree.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank`: for the class
  `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`.
* `DCAG.InvertibleLocallyFree.finiteLocallyFree_isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank`:
  for `DCAG.FiniteLocallyFree.IsFiniteLocallyFree`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

universe v u w

namespace DCAG.InvertibleLocallyFree

open AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

section Rank

variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A sheaf of modules of fixed finite rank is finite locally free, for the library class. This is
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree`, restated with
the rank implicit in the instance. -/
theorem isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) (r :
      ℕ)
    [IsFiniteLocallyFreeOfRank L r] : IsFiniteLocallyFree L :=
  IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L r

/-- A sheaf of modules of fixed finite rank is finite locally free for the
`DCAG.FiniteLocallyFree` class as well. This is the bridge that makes the Tag 05P2 consequences
— local freeness, finite type, finite presentation — available to a rank-one sheaf, since those
hang off `DCAG.FiniteLocallyFree.IsFiniteLocallyFree` and not off the library class. -/
theorem finiteLocallyFree_isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) (r :
      ℕ)
    [IsFiniteLocallyFreeOfRank L r] : DCAG.FiniteLocallyFree.IsFiniteLocallyFree L :=
  ⟨(isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank O hO L r).exists_isFiniteLocallyFreeData⟩

end Rank

end DCAG.InvertibleLocallyFree

end
