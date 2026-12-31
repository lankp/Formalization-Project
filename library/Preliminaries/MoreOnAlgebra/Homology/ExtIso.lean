/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/FieldExtensionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Ext groups and isomorphisms

An isomorphism of the second argument is an isomorphism of Ext groups, so one of them is zero if and
only if the other is.

## Main results

* `subsingleton_ext_of_iso_right`: the vanishing passes along an isomorphism of the second argument.
-/

@[expose] public section

open CategoryTheory

/-- If an Ext group is zero, then so is the Ext group with an isomorphic second argument. -/
lemma subsingleton_ext_of_iso_right {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y Y' : C} (j : Y ≅ Y') (n : ℕ) (h : Subsingleton (Abelian.Ext X Y' n)) :
    Subsingleton (Abelian.Ext X Y n) := by
  refine Function.Surjective.subsingleton
    (f := fun y : Abelian.Ext X Y' n ↦ y.comp (Abelian.Ext.mk₀ j.inv) (add_zero n))
    fun x ↦ ⟨x.comp (Abelian.Ext.mk₀ j.hom) (add_zero n), ?_⟩
  dsimp only
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, j.hom_inv_id,
    Abelian.Ext.comp_mk₀_id]
