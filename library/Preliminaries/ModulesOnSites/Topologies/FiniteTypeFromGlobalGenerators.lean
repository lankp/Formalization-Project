/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FiniteTypeFromGlobalGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# Finite type on a site implies Mathlib's finite type

`SheafOfModules.IsFiniteTypeOnSite` asks for epimorphisms from finite coproducts of copies of the
structure sheaf, on a covering of every object. Mathlib's `SheafOfModules.IsFiniteType` asks for
finite families of generating sections.

## Main results

* `DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite`: the first implies the second.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- If the restriction of a sheaf of modules to a slice has finitely many global generators, then
finitely many sections over the object of the slice generate it. -/
theorem exists_generates_of_hasFiniteGlobalGenerators_over (M : SheafOfModules.{w} R) (Z : C)
    (h : (M.over Z).HasFiniteGlobalGenerators) :
    ∃ (n : ℕ) (s : Fin n → M.val.obj (op Z)), PresheafOfModules.Generates J M.val s :=
  (hasFiniteGlobalGenerators_over_iff_exists_generates M Z).1 h

/-- The presheaf of modules underlying a sheaf of modules of finite type on the site is of finite
type. -/
theorem presheaf_isFiniteType_of_isFiniteTypeOnSite (M : SheafOfModules.{w} R)
    (h : M.IsFiniteTypeOnSite) : PresheafOfModules.IsFiniteType J M.val :=
  (isFiniteTypeOnSite_iff_isFiniteType_val M).1 h

/-- A sheaf of modules of finite type on the site is of finite type in Mathlib's sense. -/
theorem isFiniteType_of_isFiniteTypeOnSite (M : SheafOfModules.{w} R)
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (h : M.IsFiniteTypeOnSite) : M.IsFiniteType :=
  SheafOfModules.isFiniteType_of_presheaf_isFiniteType M
    (presheaf_isFiniteType_of_isFiniteTypeOnSite M h)

end DCAG.SheafOfModules

end
