/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/AlgebraicStructure/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Types of algebraic structure

## Main definitions

* `AlgebraicStructureType`: a category `C` with a faithful functor `F : C ⥤ Type v` that reflects
  isomorphisms, such that `C` has limits and filtered colimits and `F` preserves them.

## Implementation notes

The functor has values in `Type v`, for `v` the universe of the morphisms of `C`, so that the
filtered colimits that `C` has and those that `F` preserves are of one size.

## References

* [Stacks Project, Tag 007M](https://stacks.math.columbia.edu/tag/007M)
-/

@[expose] public section

open CategoryTheory

universe v u

/-- A type of algebraic structure: a category `C` with a functor `F : C ⥤ Type v` that is
faithful, preserves limits and filtered colimits, all of which exist in `C`, and reflects
isomorphisms. -/
@[stacks 007M]
structure AlgebraicStructureType where
  /-- The category. -/
  C : Type u
  /-- The morphisms of `C`. -/
  [inst_cat : Category.{v} C]
  /-- The functor to sets. -/
  F : C ⥤ Type v
  /-- `F` is faithful. -/
  [faithful : F.Faithful]
  /-- `C` has limits. -/
  [has_limits : Limits.HasLimits C]
  /-- `F` preserves limits. -/
  [preserves_limits : Limits.PreservesLimits F]
  /-- `C` has filtered colimits. -/
  [has_filtered_colimits : Limits.HasFilteredColimits C]
  /-- `F` preserves filtered colimits. -/
  [preserves_filtered_colimits : Limits.PreservesFilteredColimits F]
  /-- `F` reflects isomorphisms. -/
  [reflects_iso : F.ReflectsIsomorphisms]

attribute [instance] AlgebraicStructureType.inst_cat
  AlgebraicStructureType.faithful
  AlgebraicStructureType.has_limits
  AlgebraicStructureType.preserves_limits
  AlgebraicStructureType.has_filtered_colimits
  AlgebraicStructureType.preserves_filtered_colimits
  AlgebraicStructureType.reflects_iso
