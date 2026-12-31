/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GeneratedByGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Faithful functors reflect zero objects
-/

@[expose] public section

open CategoryTheory TopologicalSpace Limits Opposite

variable {X : TopCat.{0}} (O_X : Sheaf (Opens.grothendieckTopology X) RingCat)
  (F : SheafOfModules.{0} O_X) {I : Type}

/-- A faithful functor that preserves zero morphisms reflects zero objects. -/
theorem isZero_of_faithful {C D : Type*} [Category C] [Category D] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroMorphisms D] (G : C ⥤ D) [G.Faithful] [G.PreservesZeroMorphisms]
    {A : C} (h : IsZero (G.obj A)) : IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  exact G.map_injective (h.eq_of_tgt _ _)
