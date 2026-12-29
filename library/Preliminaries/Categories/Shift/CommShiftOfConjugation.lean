/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftOfConjugation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift

/-!
# Shift-compatibility of a transformation conjugate to an ambient one

* `CategoryTheory.NatTrans.commShift_of_conj_app` and
  `CategoryTheory.NatTrans.commShift_of_conj_lift`: a transformation between functors into a
  subcategory is shift-compatible when, after the inclusion, its components are those of a
  shift-compatible ambient transformation conjugated by shift-compatible comparison isomorphisms.
  Their instance arguments are named, so that they can be supplied explicitly when the ambient
  functors are spelled in two ways.

Both reduce, through `CategoryTheory.NatTrans.commShift_of_whiskerRight`, to the criteria of
`Preliminaries.Categories.Shift.DetectingCommShift`.
-/

@[expose] public section

universe v u v' u' v'' u''

namespace CategoryTheory.NatTrans

/-- **A transformation which, after a faithful functor commuting with the shift, is a
shift-compatible transformation conjugated by shift-compatible isomorphisms, is
shift-compatible.** This is the form in which a transformation between functors into a full
subcategory is compared with one between functors into the ambient category. -/
theorem commShift_of_conj_app {C : Type u} [Category.{v} C] {H : Type u'} [Category.{v'} H]
    {E : Type u''} [Category.{v''} E] {M : Type*} [AddMonoid M]
    [HasShift C M] [HasShift H M] [HasShift E M] (ι : H ⥤ E) [ι.Faithful] [ι.CommShift M]
    {F G : C ⥤ H} [hF : F.CommShift M] [hG : G.CommShift M] {F' G' : C ⥤ E}
    [hF' : F'.CommShift M] [hG' : G'.CommShift M] (eF : F ⋙ ι ≅ F') (eG : G ⋙ ι ≅ G')
    [heF : NatTrans.CommShift eF.hom M] [heG : NatTrans.CommShift eG.hom M] (θ : F' ⟶ G')
    [hθ : NatTrans.CommShift θ M] (τ : F ⟶ G)
    (h : ∀ K, ι.map (τ.app K) = eF.hom.app K ≫ θ.app K ≫ eG.inv.app K) :
    NatTrans.CommShift τ M := by
  refine commShift_of_whiskerRight τ ι ?_
  refine commShift_of_eq_conj eF eG θ ?_
  ext K
  simp [h K]

end CategoryTheory.NatTrans

end
