/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftOfConjugation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift

/-!
# Transformations conjugate to one that commutes with the shift
-/

@[expose] public section

universe v u v' u' v'' u''

namespace CategoryTheory.NatTrans

/-- A transformation commutes with the shift if, after a faithful functor that commutes with the
shift, it is the conjugate of one that commutes with the shift by isomorphisms that do. -/
theorem commShift_of_conj_app {C : Type u} [Category.{v} C] {H : Type u'} [Category.{v'} H]
    {E : Type u''} [Category.{v''} E] {M : Type*} [AddMonoid M]
    [HasShift C M] [HasShift H M] [HasShift E M] (ι : H ⥤ E) [ι.Faithful] [ι.CommShift M]
    {F G : C ⥤ H} [hF : F.CommShift M] [hG : G.CommShift M] {F' G' : C ⥤ E}
    [hF' : F'.CommShift M] [hG' : G'.CommShift M] (eF : F ⋙ ι ≅ F') (eG : G ⋙ ι ≅ G')
    [heF : NatTrans.CommShift eF.hom M] [heG : NatTrans.CommShift eG.hom M] (θ : F' ⟶ G')
    [hθ : NatTrans.CommShift θ M] (τ : F ⟶ G)
    (h : ∀ K, ι.map (τ.app K) = eF.hom.app K ≫ θ.app K ≫ eG.inv.app K) :
    NatTrans.CommShift τ M := by
  refine CommShift.of_comp_faithful (G := ι) ?_
  refine commShift_of_eq_conj eF eG θ ?_
  ext K
  simp [h K]

end CategoryTheory.NatTrans

end
