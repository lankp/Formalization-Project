/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/PushforwardFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Pushforward along a continuous functor with a fully faithful left adjoint

Let `u : C ⥤ D` be a continuous functor of sites with a fully faithful left adjoint `v : D ⥤ C`.
Then the direct image `u^s : Sh(D) ⥤ Sh(C)`, restriction along `u`, is fully faithful. The functor
`v` need not be continuous.

## Main results

* `CategoryTheory.Functor.fullyFaithfulRestrictionOfAdjoint`: restriction of presheaves along `u`
  is fully faithful.
* `CategoryTheory.Functor.fullyFaithfulSheafPushforwardContinuousOfAdjoint`: `u^s` is fully
  faithful.
* `CategoryTheory.Functor.isIso_counit_of_fullyFaithful_leftAdjoint`: the counit of an adjunction
  with right adjoint `u^s` is an isomorphism.

## References

* [Stacks Project, Tag 00XX](https://stacks.math.columbia.edu/tag/00XX)
* [Stacks Project, Tag 07RB](https://stacks.math.columbia.edu/tag/07RB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ w w' u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (A : Type w) [Category.{w'} A] (u : C ⥤ D) {v : D ⥤ C} (adj : v ⊣ u)

/-- If `v` is a fully faithful left adjoint of `u : C ⥤ D`, then restriction of presheaves along `u`
followed by restriction along `v` is the identity. -/
noncomputable def restrictionCompIsoIdOfAdjoint [v.Full] [v.Faithful] :
    (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op ⋙ (whiskeringLeft Dᵒᵖ Cᵒᵖ A).obj v.op ≅
      𝟭 (Dᵒᵖ ⥤ A) := by
  have : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
  exact NatIso.ofComponents
    (fun Q ↦ isoWhiskerRight (NatIso.op (asIso adj.unit)) Q ≪≫ Q.leftUnitor)
    (by intros; ext; simp)

/-- Restriction of presheaves along a functor with a fully faithful left adjoint is fully faithful.
-/
noncomputable def fullyFaithfulRestrictionOfAdjoint [v.Full] [v.Faithful] :
    ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op).FullyFaithful :=
  (Adjunction.whiskerLeft A adj.op).fullyFaithfulROfCompIsoId
    (restrictionCompIsoIdOfAdjoint A u adj)

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- The direct image of sheaves along a continuous functor with a fully faithful left adjoint is
fully faithful. -/
noncomputable def fullyFaithfulSheafPushforwardContinuousOfAdjoint
    [u.IsContinuous J K] [v.Full] [v.Faithful] :
    (u.sheafPushforwardContinuous A J K).FullyFaithful := by
  have hpre := fullyFaithfulRestrictionOfAdjoint A u adj
  have := hpre.full
  have := hpre.faithful
  have : (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).Full :=
    Full.of_iso (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  have : (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).Faithful :=
    Faithful.of_iso (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  have := Full.of_comp_faithful (u.sheafPushforwardContinuous A J K) (sheafToPresheaf J A)
  have := Faithful.of_comp (u.sheafPushforwardContinuous A J K) (sheafToPresheaf J A)
  exact FullyFaithful.ofFullyFaithful _

include adj in
/-- If the continuous functor `u` has a fully faithful left adjoint, then the counit of an
adjunction with right adjoint `u^s` is an isomorphism. -/
theorem isIso_counit_of_fullyFaithful_leftAdjoint
    [u.IsContinuous J K] [v.Full] [v.Faithful]
    {L : Sheaf J A ⥤ Sheaf K A} (adjSh : L ⊣ u.sheafPushforwardContinuous A J K) :
    IsIso adjSh.counit := by
  have hff := fullyFaithfulSheafPushforwardContinuousOfAdjoint A u adj J K
  have := hff.full
  have := hff.faithful
  exact adjSh.counit_isIso_of_R_fully_faithful

end CategoryTheory.Functor
