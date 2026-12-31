/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftTwoDataTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoPostcomp
public import Preliminaries.Categories.Shift.CommShiftCompOfEqData

/-!
# Equal shift structures

`CategoryTheory.NatTrans.CommShift` is transported along equalities of the shift structures of the
source and the target. -/

@[expose] public section

namespace CategoryTheory

namespace NatTrans

/-- `CategoryTheory.NatTrans.CommShift` is transported along equalities of the shift structures of
the source and the target. -/
theorem commShift_of_eq_data {C D : Type*} [Category* C] [Category* D]
    {M : Type*} [AddMonoid M] [HasShift C M] [HasShift D M] {F G : C ⥤ D}
    {dF dF' : F.CommShift M} {dG dG' : G.CommShift M} (hF : dF = dF') (hG : dG = dG')
    (τ : F ⟶ G) (h : @NatTrans.CommShift _ _ _ _ F G τ M _ _ _ dF dG) :
    @NatTrans.CommShift _ _ _ _ F G τ M _ _ _ dF' dG' := by
  subst hF hG
  exact h

end NatTrans

end CategoryTheory

end
