/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Objects with finite total Hom into a given object

Let `C` be a category with shifts, linear over a commutative ring `A`, and `N` an object.  This file
defines the property of the objects `M` for which all the modules `M ⟶ N⟦n⟧` are finite and all but
finitely many of them are zero.

## Main definitions

* `CategoryTheory.ObjectProperty.finiteTotalHom`: the property of these objects.

## Main results

* `CategoryTheory.ObjectProperty.finite_directSum_of_finiteTotalHom`: the direct sum of the modules
  `M ⟶ N⟦n⟧` is finite.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

variable (A : Type*) [CommRing A] {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [Linear A C] (N : C)

/-- The objects `M` of `C` for which every module `M ⟶ N⟦n⟧` is finite and all but finitely many of
them are zero. -/
def finiteTotalHom : ObjectProperty C := fun M ↦
  (∀ n : ℤ, Module.Finite A (M ⟶ N⟦n⟧)) ∧
    {n : ℤ | ¬ Subsingleton (M ⟶ N⟦n⟧)}.Finite

variable {A N}

/-- For `M` with finite total Hom into `N`, the direct sum of the modules `M ⟶ N⟦n⟧` is a finite
`A`-module. -/
lemma finite_directSum_of_finiteTotalHom {M : C} (hM : finiteTotalHom A N M) :
    Module.Finite A (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) := by
  let s := hM.2.toFinset
  let V : ℤ → Type _ := fun n ↦ (M ⟶ N⟦n⟧)
  have h : (⨆ n ∈ s, LinearMap.range (DirectSum.lof A ℤ V n)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v ↦ ?_
    induction v using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add v w hv hw => exact Submodule.add_mem _ hv hw
    | of n x =>
      by_cases hn : n ∈ s
      · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ⟨x, rfl⟩)
      · have : Subsingleton (V n) := by
          by_contra hn'
          exact hn (hM.2.mem_toFinset.2 hn')
        rw [Subsingleton.elim x 0, map_zero]
        exact Submodule.zero_mem _
  refine ⟨h ▸ Submodule.fg_biSup s _ fun n _ ↦ ?_⟩
  have := hM.1 n
  rw [LinearMap.range_eq_map]
  exact Submodule.FG.map _ Module.Finite.fg_top

end CategoryTheory.ObjectProperty
