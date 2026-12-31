/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/BaseChangeTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The transition morphism between two base changes of a morphism of schemes

For a morphism `f : X ⟶ S` and a morphism `g : T' ⟶ T` of schemes over `S`, the induced morphism
`X ×_S T' ⟶ X ×_S T` is the base change of `g` along `X ×_S T ⟶ T`.

## Main definitions

* `DCAG.BaseChange.transition`: the morphism `X ×_S T' ⟶ X ×_S T`

## Main results

* `DCAG.BaseChange.transition_isPullback`: `X ×_S T'` is `(X ×_S T) ×_T T'`
* `DCAG.BaseChange.transition_flat`: the morphism is flat if `g` is
* `DCAG.BaseChange.exists_transition_preimage`: a point of `X ×_S T` lifts to `X ×_S T'` if its
  image in `T` lifts to `T'`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.BaseChange

variable {X S : Scheme.{u}} (f : X ⟶ S) {T T' : Over S}

/-- The morphism `X ×_S T' ⟶ X ×_S T` induced by a morphism `T' ⟶ T` of schemes over `S`. -/
noncomputable def transition (g : T' ⟶ T) :
    pullback f T'.hom ⟶ pullback f T.hom :=
  pullback.lift (pullback.fst f T'.hom) (pullback.snd f T'.hom ≫ g.left) (by
    simpa [Category.assoc, g.w] using pullback.condition (f := f) (g := T'.hom))

/-- The transition morphism is a morphism over `X`. -/
@[simp]
theorem transition_comp_fst (g : T' ⟶ T) :
    transition f g ≫ pullback.fst f T.hom = pullback.fst f T'.hom :=
  pullback.lift_fst _ _ _

/-- The transition morphism `X ×_S T' ⟶ X ×_S T` is the base change of `T' ⟶ T`. -/
theorem transition_isPullback (g : T' ⟶ T) :
    IsPullback (transition f g) (pullback.snd f T'.hom) (pullback.snd f T.hom) g.left := by
  refine IsPullback.of_iso_pullback ⟨?_⟩
    ((pullbackLeftPullbackSndIso f T.hom g.left ≪≫ pullback.congrHom rfl g.w).symm) ?_ ?_
  · exact pullback.lift_snd _ _ _
  · refine pullback.hom_ext ?_ ?_ <;>
      simp [transition, pullback.map]
  · simp [pullback.map]

/-- The transition morphism along a flat morphism is flat. -/
theorem transition_flat (g : T' ⟶ T) (hg : Flat g.left) : Flat (transition f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (transition_isPullback f g).flip hg

/-- Let `T' ⟶ T` be a flat morphism of schemes over `S`. A point of `X ×_S T` lifts to `X ×_S T'` if
its image in `T` lifts to `T'`. -/
theorem exists_transition_preimage (g : T' ⟶ T) (hg : Flat g.left)
    (z : (pullback f T.hom : Scheme.{u})) (y₀ : T'.left)
    (hy₀ : g.left.base y₀ = (pullback.snd f T.hom).base z) :
    ∃ y, (transition f g).base y = z := by
  have _ : Scheme.IsJointlySurjectivePreserving (@Flat) :=
    Scheme.isJointlySurjectivePreserving _
  obtain ⟨v, hv⟩ := Scheme.IsJointlySurjectivePreserving.exists_preimage_snd_triplet_of_prop
    (P := @Flat) hg y₀ z hy₀
  have hsq := (transition_isPullback f g).flip
  refine ⟨hsq.isoPullback.inv.base v, ?_⟩
  rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_snd]
  exact hv

end DCAG.BaseChange
