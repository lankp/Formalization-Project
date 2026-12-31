/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftTwoInv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Preliminaries.Tags.StacksAttribute

/-!
# The inverse of an isomorphism of bifunctors that commutes with the shifts
-/

@[expose] public section

namespace CategoryTheory

open Category _root_.CategoryTheory.Functor

namespace NatTrans.CommShift₂

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]
  {G G' : C₁ ⥤ C₂ ⥤ D} (e : G ≅ G') (h : CommShift₂Setup D M)
  [G.CommShift₂ h] [G'.CommShift₂ h]

/-- The inverse of an isomorphism of bifunctors that commutes with the shifts commutes with them. -/
instance of_iso_inv [NatTrans.CommShift₂ e.hom h] : NatTrans.CommShift₂ e.inv h where
  commShift_app X₁ := by
    have : NatTrans.CommShift (e.app X₁).hom M :=
      NatTrans.CommShift₂.commShift_app (τ := e.hom) (h := h) X₁
    exact NatTrans.CommShift.of_iso_inv (e.app X₁) M
  commShift_flipApp X₂ := by
    -- the flipped isomorphism, ascribed at the `G.flip` spelling the instances are stored at:
    -- `(flipFunctor C₁ C₂ D).obj G` is definitionally `G.flip` but instance search does not
    -- unfold it, and `commShiftFlipObj` is registered for the latter
    let ef : G.flip ≅ G'.flip := (flipFunctor C₁ C₂ D).mapIso e
    have : NatTrans.CommShift (ef.app X₂).hom M :=
      NatTrans.CommShift₂.commShift_flipApp (τ := e.hom) (h := h) X₂
    exact NatTrans.CommShift.of_iso_inv (ef.app X₂) M

/-- `CategoryTheory.NatTrans.CommShift₂.of_iso_inv` at the standard `ℤ` setup
`CategoryTheory.CommShift₂Setup.int`, with Mathlib's sign `(-1) ^ (p * q)`. -/
theorem of_iso_invInt {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Preadditive D] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] {G G' : C₁ ⥤ C₂ ⥤ D}
    [G.CommShift₂Int] [G'.CommShift₂Int] (e : G ≅ G') [NatTrans.CommShift₂Int e.hom] :
    NatTrans.CommShift₂Int e.inv :=
  of_iso_inv e CommShift₂Setup.int

end NatTrans.CommShift₂

end CategoryTheory

end
