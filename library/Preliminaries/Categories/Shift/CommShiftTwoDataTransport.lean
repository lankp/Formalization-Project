/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftTwoDataTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoPostcomp
public import Preliminaries.Categories.Shift.CommShiftCompOfEqData

/-!
# Transporting `NatTrans.CommShift` along equalities of the commutation data

`CategoryTheory.NatTrans.CommShift τ M` takes the `CategoryTheory.Functor.CommShift` structures
of the source and the target of `τ` as instance arguments. This file shows that it transports
along equalities of these structures, and records the one-variable commutation data of the
closure instances `postcomp`, `precomp₁` and `precomp₂` of `CategoryTheory.Functor.CommShift₂`.

## Main results

* `CategoryTheory.NatTrans.commShift_of_eq_data`: a `NatTrans.CommShift` transports along
  equalities of the two commutation data.
-/

@[expose] public section

namespace CategoryTheory

namespace NatTrans

/-- `CategoryTheory.NatTrans.CommShift` transports along equalities of the source and target
commutation data. -/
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
