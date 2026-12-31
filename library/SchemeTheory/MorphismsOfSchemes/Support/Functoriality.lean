/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs

/-!
# Supports in exact sequences

## Main results

* `SheafOfModules.supp_eq_empty_of_isZero`: a zero module has empty support.
* `SheafOfModules.supp_subset_union_of_exact`: if `ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃` is exact, then `Supp ℱ₂ ⊆ Supp ℱ₁ ∪
  Supp ℱ₃`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroObject

universe u

namespace SheafOfModules

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- A point `x` lies in `Supp ℱ` if and only if the stalk `ℱ_x`, as an abelian group, is nonzero. -/
lemma mem_supp_iff_nontrivial_stalkAddCommGroupFunctor_obj (F : SheafOfModules.{u} R) (x : T) :
    x ∈ supp F ↔
      Nontrivial
        ((AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor R x).obj F) :=
  mem_supp_iff_nontrivial_stalk F x

/-- A zero module has empty support. -/
lemma supp_eq_empty_of_isZero {F : SheafOfModules.{u} R} (hF : IsZero F) : supp F = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_supp_iff_nontrivial_stalkAddCommGroupFunctor_obj]
  exact not_nontrivial_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero
    ((AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor R x).map_isZero hF))

/-- If `ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃` is exact, then `Supp ℱ₂ ⊆ Supp ℱ₁ ∪ Supp ℱ₃`. -/
lemma supp_subset_union_of_exact (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.Exact) :
    supp S.X₂ ⊆ supp S.X₁ ∪ supp S.X₃ := by
  intro x hx
  by_contra hxu
  have key (X : SheafOfModules.{u} R) (hX : x ∉ supp X)
      (a : (AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor R x).obj X) : a = 0 := by
    rw [mem_supp_iff_nontrivial_stalkAddCommGroupFunctor_obj] at hX
    have := not_nontrivial_iff_subsingleton.1 hX
    exact Subsingleton.elim a 0
  have h₁ := key S.X₁ fun h ↦ hxu (.inl h)
  have h₃ := key S.X₃ fun h ↦ hxu (.inr h)
  have hfun := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact R S).mp hS x)
  obtain ⟨a, ha⟩ := (nontrivial_iff_exists_ne
    (0 : (AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor R x).obj S.X₂)).mp
      ((mem_supp_iff_nontrivial_stalkAddCommGroupFunctor_obj S.X₂ x).mp hx)
  obtain ⟨b, hb⟩ := (hfun a).mp (h₃ _)
  refine ha ?_
  rw [← hb, h₁ b]
  exact map_zero _

end SheafOfModules
