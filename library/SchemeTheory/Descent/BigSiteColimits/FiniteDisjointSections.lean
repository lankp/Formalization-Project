/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/FiniteDisjointSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The sheaf condition for sections of a sheaf of modules

## Main results

* `SheafOfModules.isSheafFor_ofArrows`: the sheaf condition for a covering family.
* `SheafOfModules.injective_restrict`: a section is determined by its restrictions to the members of
  a covering.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The sections of a sheaf of modules are a sheaf of sets. -/
lemma isSheaf_sections (M : SheafOfModules.{m} R) :
    Presheaf.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}) :=
  ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{m})).obj
    ⟨M.val.presheaf, M.isSheaf⟩).2

/-- The sections of a sheaf of modules satisfy the sheaf condition for a covering family. -/
lemma isSheafFor_ofArrows (M : SheafOfModules.{m} R) {W : C} {I : Type w} {V : I → C}
    (a : ∀ i, V i ⟶ W) (ha : Sieve.ofArrows V a ∈ J W) :
    Presieve.IsSheafFor (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
      (Presieve.ofArrows V a) := by
  rw [Presieve.isSheafFor_iff_generate]
  exact M.isSheaf_sections.isSheafFor _ ha

/-- The restrictions of a section to the members of a family are compatible. -/
lemma compatible_restrict (M : SheafOfModules.{m} R) {W : C} {I : Type w} {V : I → C}
    (a : ∀ i, V i ⟶ W) (n : M.val.obj (op W)) :
    Presieve.Arrows.Compatible (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}) a
      (fun i ↦ M.val.restrictₛₗ (a i).op n) := by
  intro i j Z gi gj hcomm
  change M.val.map gi.op (M.val.map (a i).op n) = M.val.map gj.op (M.val.map (a j).op n)
  rw [← M.val.map_comp_apply, ← M.val.map_comp_apply, ← op_comp, ← op_comp, hcomm]

/-- A section of a sheaf of modules is determined by its restrictions to the members of a
covering. -/
theorem injective_restrict (M : SheafOfModules.{m} R) {W : C} {I : Type w} {V : I → C}
    (a : ∀ i, V i ⟶ W) (ha : Sieve.ofArrows V a ∈ J W) :
    Function.Injective
      fun n : M.val.obj (op W) ↦ fun i ↦ M.val.restrictₛₗ (a i).op n := by
  intro n n' h
  obtain ⟨t, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ a).1
    (M.isSheafFor_ofArrows a ha) (fun i ↦ M.val.restrictₛₗ (a i).op n)
    (M.compatible_restrict a n)
  exact (huniq n (fun _ ↦ rfl)).trans (huniq n' (fun i ↦ (congrFun h i).symm)).symm

end SheafOfModules
