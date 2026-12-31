/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Topology.Category.TopCat.Opens

/-!
# Global sections of a presheaf of modules on a space

A section of a presheaf of modules on a topological space is an element over the whole space.

## Main definitions

* `DCAG.PresheafOfModules.sectionOfTop`: the section with a given value on the whole space.

## Main results

* `DCAG.PresheafOfModules.sections_ext_top`: a section is determined by that value.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe w r t

namespace DCAG.PresheafOfModules

variable {Z : TopCat.{t}} {R : (Opens Z)ᵒᵖ ⥤ RingCat.{r}}

/-- The section of a presheaf of modules on a space with value `m` on the whole space. -/
def sectionOfTop (M : _root_.PresheafOfModules.{w} R) (m : M.obj (op ⊤)) : M.sections :=
  M.sectionsMk (fun V ↦ M.map (homOfLE le_top : V.unop ⟶ ⊤).op m) fun {V W} f ↦ by
    rw [← M.map_comp_apply]
    exact M.congr_map_apply (Subsingleton.elim _ _) m

/-- The value of `sectionOfTop M m` on an open `V` is the restriction of `m` to `V`. -/
@[simp]
lemma sectionOfTop_val (M : _root_.PresheafOfModules.{w} R) (m : M.obj (op ⊤)) (V : Opens Z) :
    (sectionOfTop M m).val (op V) = M.map (homOfLE le_top : V ⟶ ⊤).op m :=
  rfl

/-- The value of `sectionOfTop M m` on the whole space is `m`. -/
@[simp]
lemma sectionOfTop_val_top (M : _root_.PresheafOfModules.{w} R) (m : M.obj (op ⊤)) :
    (sectionOfTop M m).val (op ⊤) = m := by
  rw [sectionOfTop_val, M.congr_map_apply (Subsingleton.elim _ (𝟙 (op (⊤ : Opens Z)))) m]
  simp

/-- A section of a presheaf of modules on a space is determined by its value on the whole
space. -/
lemma sections_ext_top {M : _root_.PresheafOfModules.{w} R} {s s' : M.sections}
    (h : s.val (op ⊤) = s'.val (op ⊤)) : s = s' := by
  refine _root_.PresheafOfModules.sections_ext _ _ fun V ↦ ?_
  rw [← M.sections_property (f := (homOfLE le_top : V.unop ⟶ ⊤).op) s,
    ← M.sections_property (f := (homOfLE le_top : V.unop ⟶ ⊤).op) s', h]

end DCAG.PresheafOfModules
