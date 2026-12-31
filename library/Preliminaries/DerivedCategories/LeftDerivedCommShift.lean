/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Shift.Opposite
public import Preliminaries.DerivedCategories.DerivedCategory.Opposite

/-!
# Left derived functors and shifts

A left derived functor of a functor that commutes with shifts commutes with shifts, and so does its
comparison.  Mathlib has this for right derived functors; the opposite categories give it here.

## Main results

* `CategoryTheory.Functor.IsLeftDerivedFunctor.commShift`: the left derived functor commutes with
  shifts.
* `CategoryTheory.Functor.IsLeftDerivedFunctor.commShift_comparison`: its comparison is compatible
  with shifts.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor.IsLeftDerivedFunctor

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] (LF : H ⥤ D) {F : C ⥤ D}
  {L : C ⥤ H} (α : L ⋙ LF ⟶ F) (W : MorphismProperty C) [L.IsLocalization W]
  [LF.IsLeftDerivedFunctor α W] (M : Type*) [AddGroup M] [HasShift C M] [HasShift D M]
  [HasShift H M]

local instance : (OppositeShift.functor M L).IsLocalization
    (W.op : MorphismProperty (OppositeShift C M)) :=
  inferInstanceAs (L.op.IsLocalization W.op)

local instance [W.IsCompatibleWithShift M] :
    MorphismProperty.IsCompatibleWithShift (C := OppositeShift C M) W.op M :=
  ⟨fun a ↦ by
    ext X Y f
    exact MorphismProperty.IsCompatibleWithShift.iff W f.unop a⟩

/-- The comparison of a left derived functor, in the opposite categories. -/
abbrev opComparison :
    OppositeShift.functor M F ⟶ OppositeShift.functor M L ⋙ OppositeShift.functor M LF :=
  NatTrans.op α

/-- The opposite of a left derived functor is a right derived functor of the opposite functor. -/
lemma isRightDerivedFunctor_op : (OppositeShift.functor M LF).IsRightDerivedFunctor
    (opComparison LF α M) (W.op : MorphismProperty (OppositeShift C M)) :=
  have := isRightKanExtension LF α W
  ⟨isLeftKanExtension_op LF α⟩

variable [W.IsCompatibleWithShift M] [F.CommShift M] [L.CommShift M]

/-- A left derived functor of a functor that commutes with shifts commutes with shifts. -/
@[instance_reducible]
def commShift : LF.CommShift M :=
  have := isRightDerivedFunctor_op LF α W M
  letI := IsRightDerivedFunctor.commShift (OppositeShift.functor M LF) (opComparison LF α M)
    (W.op : MorphismProperty (OppositeShift C M)) M
  commShiftUnop M LF

/-- The comparison of a left derived functor is compatible with `commShift`. -/
lemma commShift_comparison :
    letI := commShift LF α W M
    NatTrans.CommShift α M := by
  let := commShift LF α W M
  refine ⟨fun b ↦ ?_⟩
  ext X
  have := isRightDerivedFunctor_op LF α W M
  let := IsRightDerivedFunctor.commShift (OppositeShift.functor M LF) (opComparison LF α M)
    (W.op : MorphismProperty (OppositeShift C M)) M
  have h : ((LF.commShiftIso b).inv.app (L.obj X) ≫ LF.map ((L.commShiftIso b).inv.app X)) ≫
      α.app (X⟦b⟧) = (α.app X)⟦b⟧' ≫ (F.commShiftIso b).inv.app X :=
    congrArg Quiver.Hom.unop (IsRightDerivedFunctor.comp_map_commShiftIso_hom_app
      (OppositeShift.functor M LF) (opComparison LF α M)
      (W.op : MorphismProperty (OppositeShift C M)) M b (Opposite.op X))
  dsimp
  rw [commShiftIso_comp_hom_app, ← cancel_epi (LF.map ((L.commShiftIso b).inv.app X)),
    ← cancel_epi ((LF.commShiftIso b).inv.app (L.obj X))]
  simp only [Category.assoc, ← LF.map_comp_assoc, Iso.inv_hom_id_app, LF.map_id, Category.id_comp]
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, comp_obj,
    Category.comp_id] using (h =≫ (F.commShiftIso b).hom.app X).symm

end CategoryTheory.Functor.IsLeftDerivedFunctor

end
