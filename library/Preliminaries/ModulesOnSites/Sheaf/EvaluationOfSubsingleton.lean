/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EvaluationOfSubsingleton.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective

/-!
# Sections over an open with one point
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

/-- If the open `W` has exactly one point, then the functor of sections over `W` preserves
epimorphisms of sheaves of modules. -/
theorem preservesEpimorphisms_evaluation_of_subsingleton {T : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) (W : Opens T) [Subsingleton W]
    [Nonempty W] : (SheafOfModules.evaluation.{u} R (op W)).PreservesEpimorphisms where
  preserves {M N} φ hφ := by
    rw [ModuleCat.epi_iff_surjective]
    intro t
    obtain ⟨x, hx⟩ := ‹Nonempty W›
    have hcov := DCAG.SheafOfModules.EpiMono.imageSieve_mem_of_epi φ t
    obtain ⟨U, i, ⟨s, hs⟩, hxU⟩ := hcov x hx
    have hUW : U = W := le_antisymm (leOfHom i) fun y hy ↦ by
      obtain rfl : y = x := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : W) ⟨x, hx⟩)
      exact hxU
    subst U
    obtain rfl : i = 𝟙 W := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id] at hs
    exact ⟨s, hs⟩

end DCAG.SheafOfModules
