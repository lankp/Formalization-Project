/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Simplicial/ComponentSumNaturality/ComponentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# The universe of an `Ext`-group

## Main definitions

* `CategoryTheory.Abelian.Ext.chgUnivAddEquiv`: Mathlib's change of universe `Ext.chgUniv` as an
  additive equivalence.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Abelian.Ext

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasExt.{w'} C]

/-- The change of universe of an `Ext`-group is additive. -/
theorem chgUniv_add {X Y : C} {n : ℕ} (e₁ e₂ : Ext.{w} X Y n) :
    chgUniv.{w'} (e₁ + e₂) = chgUniv.{w'} e₁ + chgUniv.{w'} e₂ := by
  let := HasDerivedCategory.standard C
  have h {e : Ext.{w} X Y n} : (chgUniv.{w'} e).hom = e.hom := homEquiv_chgUniv e
  ext
  rw [add_hom, h, h, h, add_hom]

/-- The change of universe of an `Ext`-group as an additive equivalence. -/
def chgUnivAddEquiv {X Y : C} {n : ℕ} : Ext.{w} X Y n ≃+ Ext.{w'} X Y n where
  __ := chgUniv.{w'}
  map_add' := chgUniv_add

end CategoryTheory.Abelian.Ext

end
