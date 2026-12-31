/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DevissageNoetherian/EmptySupportVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs

/-!
# A sheaf of modules with empty support is zero

A sheaf of modules over a sheaf of rings on a topological space whose stalks are all zero is a zero
object.

## Main results

* `SheafOfModules.isZero_of_supp_eq_empty`: A sheaf of modules with empty support is a zero object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace SheafOfModules

/-- A sheaf of modules with empty support is a zero object. -/
theorem isZero_of_supp_eq_empty {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (F : SheafOfModules.{u} R) (h : supp F = ∅) : IsZero F := by
  have hst : ∀ x : X,
      Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) := by
    intro x
    refine not_nontrivial_iff_subsingleton.mp fun hnt ↦ ?_
    have hx := (mem_supp_iff_nontrivial_stalk F x).mpr hnt
    rw [h] at hx
    exact hx
  have hsec : ∀ U : Opens X, Subsingleton (ToType (F.val.obj (op U))) := by
    intro U
    refine ⟨fun s t ↦ ?_⟩
    refine TopCat.Presheaf.IsSheaf.section_ext F.isSheaf (U := op U) fun x hx ↦ ?_
    have := hst x
    obtain ⟨W, hxW, iU, iV, he⟩ :=
      TopCat.Presheaf.germ_eq (C := Ab.{u}) F.val.presheaf x hx hx s t (Subsingleton.elim _ _)
    exact ⟨W, leOfHom iU, hxW, by
      rw [Subsingleton.elim (homOfLE (leOfHom iU)) iU, he, Subsingleton.elim iV iU]⟩
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ (hsec U.unop).elim _ _

end SheafOfModules
