/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/LeftDerivedCounitCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Shift.Opposite
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
import all Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange

/-!
# The counit of a left derived functor and the shift

## Main results

* `CategoryTheory.Functor.IsLeftDerivedFunctor.natTrans_commShift`: the natural transformation
  `L ⋙ LF ⟶ F` of a left derived functor `LF` of `F` is compatible with the shifts.

## Implementation notes

The module `Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange` is also imported with its bodies:
the proof needs the definition of `DCAG.PseudoCoherence.leftDerivedCommShift`.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor.IsLeftDerivedFunctor

open CategoryTheory CategoryTheory.Functor

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (LF : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H}
  (α : L ⋙ LF ⟶ F) (W : MorphismProperty C) [L.IsLocalization W]
  [LF.IsLeftDerivedFunctor α W]
  (M : Type*) [AddGroup M] [HasShift C M] [HasShift D M] [HasShift H M]
  [W.IsCompatibleWithShift M] [F.CommShift M] [L.CommShift M]

/-- The natural transformation `L ⋙ LF ⟶ F` of a left derived functor `LF` of `F` is compatible with
the shifts, for the structure `DCAG.PseudoCoherence.leftDerivedCommShift` on `LF`. -/
lemma natTrans_commShift :
    letI := DCAG.PseudoCoherence.leftDerivedCommShift LF α W M
    NatTrans.CommShift α M := by
  let Wo : MorphismProperty (OppositeShift C M) := W.op
  let Lo := OppositeShift.functor M L
  let Fo := OppositeShift.functor M F
  let LFo := OppositeShift.functor M LF
  let αo : Fo ⟶ Lo ⋙ LFo := NatTrans.op α
  have : Lo.IsLocalization Wo := inferInstanceAs (L.op.IsLocalization W.op)
  have : Wo.IsCompatibleWithShift M := ⟨fun b ↦ by
    ext X Y f
    exact MorphismProperty.IsCompatibleWithShift.iff W f.unop b⟩
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension LF α W
  have : LFo.IsRightDerivedFunctor αo Wo := ⟨isLeftKanExtension_op LF α⟩
  let : LFo.CommShift M := Functor.IsRightDerivedFunctor.commShift LFo αo Wo M
  let := DCAG.PseudoCoherence.leftDerivedCommShift LF α W M
  refine ⟨fun b ↦ ?_⟩
  ext X
  have h := congrArg Quiver.Hom.unop
    (Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app LFo αo Wo M b
      (Opposite.op X))
  replace h : ((LF.commShiftIso b).inv.app (L.obj X) ≫
      LF.map ((L.commShiftIso b).inv.app X)) ≫ α.app (X⟦b⟧) =
    (α.app X)⟦b⟧' ≫ (F.commShiftIso b).inv.app X := h
  dsimp
  rw [Functor.commShiftIso_comp_hom_app, ← cancel_epi (LF.map ((L.commShiftIso b).inv.app X)),
    ← cancel_epi ((LF.commShiftIso b).inv.app (L.obj X))]
  simp only [Category.assoc, ← LF.map_comp_assoc, Iso.inv_hom_id_app,
    LF.map_id, Category.id_comp]
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, Category.comp_id] using
    (h =≫ (F.commShiftIso b).hom.app X).symm

end CategoryTheory.Functor.IsLeftDerivedFunctor

end
