/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/LeftDerivedNatTransCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Natural transformations of left derived functors and the shift

## Main results

* `CategoryTheory.Functor.leftDerivedNatTrans_commShift`: the transformation of left derived
  functors induced by a transformation compatible with the shifts is compatible with the shifts.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory Category

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (LF' LF : D ⥤ H) {F F' : C ⥤ H} {L : C ⥤ D}
  (α' : L ⋙ LF' ⟶ F') (α : L ⋙ LF ⟶ F) (W : MorphismProperty C)
  [L.IsLocalization W] [LF.IsLeftDerivedFunctor α W]
  (M : Type*) [AddGroup M] [HasShift C M] [HasShift D M] [HasShift H M]
  [F.CommShift M] [F'.CommShift M] [L.CommShift M] [LF.CommShift M] [LF'.CommShift M]
  [NatTrans.CommShift α M] [NatTrans.CommShift α' M]

/-- Let `LF` and `LF'` be left derived functors of `F` and `F'`, compatibly with the shifts. If
`τ : F' ⟶ F` is compatible with the shifts, then so is the induced transformation `LF' ⟶ LF`. -/
lemma leftDerivedNatTrans_commShift (τ : F' ⟶ F) [NatTrans.CommShift τ M] :
    NatTrans.CommShift (leftDerivedNatTrans LF' LF α' α W τ) M := by
  refine ⟨fun a ↦ ?_⟩
  let θ := leftDerivedNatTrans LF' LF α' α W τ
  have hθ (Y : C) : θ.app (L.obj Y) ≫ α.app Y = α'.app Y ≫ τ.app Y :=
    leftDerivedNatTrans_app LF' LF α' α W τ Y
  have : (shiftFunctor H a).IsRightAdjoint := inferInstance
  refine leftDerived_ext (LF ⋙ shiftFunctor H a)
    ((associator L LF (shiftFunctor H a)).inv ≫ whiskerRight α (shiftFunctor H a)) W
    (shiftFunctor D a ⋙ LF') _ _ ?_
  ext X
  dsimp
  let u := (L.commShiftIso a).hom.app X
  have : IsIso u := inferInstanceAs (IsIso ((L.commShiftIso a).hom.app X))
  have hL : LF'.map u ≫ (LF'.commShiftIso a).hom.app (L.obj X) ≫
      (θ.app (L.obj X))⟦a⟧' ≫ (α.app X)⟦a⟧' =
        θ.app (L.obj (X⟦a⟧)) ≫ α.app (X⟦a⟧) ≫ (F.commShiftIso a).hom.app X := by
    rw [← Functor.map_comp (shiftFunctor H a), hθ, Functor.map_comp, ← assoc (LF'.map _),
      ← Functor.commShiftIso_comp_hom_app, NatTrans.shift_app_comm_assoc,
      NatTrans.shift_app_comm, ← assoc, ← hθ, assoc]
  have hu : LF'.map u ≫ θ.app ((L.obj X)⟦a⟧) = θ.app (L.obj (X⟦a⟧)) ≫ LF.map u :=
    θ.naturality u
  have hR : LF'.map u ≫ θ.app ((L.obj X)⟦a⟧) ≫ (LF.commShiftIso a).hom.app (L.obj X) ≫
      (α.app X)⟦a⟧' = θ.app (L.obj (X⟦a⟧)) ≫ α.app (X⟦a⟧) ≫ (F.commShiftIso a).hom.app X := by
    rw [← assoc (LF'.map _), hu, assoc, ← assoc (LF.map _),
      ← Functor.commShiftIso_comp_hom_app, NatTrans.shift_app_comm]
  rw [← cancel_epi (LF'.map u)]
  simp only [id_comp, assoc]
  exact hL.trans hR.symm

end CategoryTheory.Functor

end
