/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/Equivariant/ActionGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.Equivariant.ActionArrows

/-!
# The groupoid scheme attached to an equivariant scheme

For an equivariant scheme `V` for a groupoid scheme `G`, this file assembles the action arrows of
`V` into a groupoid scheme `AlgebraicGeometry.equivariantActionGroupoid V`, whose objects are the
objects of `V` and whose arrows are the pairs of an object and an arrow of `G` acting on it.

## References

* [Stacks Project, Tag 0APE](https://stacks.math.columbia.edu/tag/0APE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G : GroupoidScheme S} (V : EquivariantScheme G)

/-- The arrow of `G` under the identity arrow at the target of `f` is the identity arrow at the
target of the arrow under `f`. -/
private theorem comp_target_identity_base {T : Over S} (f : T ⟶ equivariantActionArrows V) :
    (f ≫ equivariantActionArrowTarget V ≫ equivariantActionArrowIdentity V) ≫
        equivariantActionArrowBase V =
      (f ≫ equivariantActionArrowBase V) ≫ G.target ≫ G.identity := by
  simpa only [Category.assoc, equivariantActionArrowIdentity_base] using
    congrArg (· ≫ G.identity) (equivariantActionArrowCondition V f)

/-- The arrow of `G` under the identity arrow at the source of `f` is the identity arrow at the
source of the arrow under `f`. -/
private theorem comp_source_identity_base {T : Over S} (f : T ⟶ equivariantActionArrows V) :
    (f ≫ equivariantActionArrowSource V ≫ equivariantActionArrowIdentity V) ≫
        equivariantActionArrowBase V =
      (f ≫ equivariantActionArrowBase V) ≫ G.source ≫ G.identity := by
  simpa only [Category.assoc, equivariantActionArrowIdentity_base] using
    congrArg (· ≫ G.identity) (equivariantActionArrowSource_obj V f)

/-- The arrow of `G` under an inverse arrow is the inverse of the arrow under it. -/
private theorem comp_inverse_base {T : Over S} (f : T ⟶ equivariantActionArrows V) :
    (f ≫ equivariantActionArrowInverse V) ≫ equivariantActionArrowBase V =
      (f ≫ equivariantActionArrowBase V) ≫ G.inverse := by
  rw [Category.assoc, equivariantActionArrowInverse_base, Category.assoc]

/-- The identity arrow at the target of an arrow is a left identity for it. -/
private theorem equivariantActionArrowComposition_left_identity {T : Over S}
    (f : T ⟶ equivariantActionArrows V)
    (w : (f ≫ equivariantActionArrowTarget V ≫ equivariantActionArrowIdentity V) ≫
        equivariantActionArrowSource V =
      f ≫ equivariantActionArrowTarget V) :
    pullback.lift _ _ w ≫ equivariantActionArrowComposition V =
      f := by
  refine equivariantActionArrow_ext V _ _ ?_ ?_
  · rw [lift_equivariantActionArrowComposition_target]
    simp only [Category.assoc, equivariantActionArrowIdentity_target, Category.comp_id]
  · rw [lift_equivariantActionArrowComposition_base]
    refine (groupoidCompose_arrow_eq _ _ _ _ _
      (by simp only [Category.assoc, G.source_identity, Category.comp_id]) ?_ ?_).trans
        (G.left_identity T (f ≫ equivariantActionArrowBase V) _)
    · exact comp_target_identity_base V f
    · rfl

/-- The identity arrow at the source of an arrow is a right identity for it. -/
private theorem equivariantActionArrowComposition_right_identity {T : Over S}
    (f : T ⟶ equivariantActionArrows V)
    (w : f ≫ equivariantActionArrowSource V =
      (f ≫ equivariantActionArrowSource V ≫ equivariantActionArrowIdentity V) ≫
        equivariantActionArrowTarget V) :
    pullback.lift _ _ w ≫ equivariantActionArrowComposition V =
      f := by
  refine equivariantActionArrow_ext V _ _ ?_ ?_
  · rw [lift_equivariantActionArrowComposition_target]
  · rw [lift_equivariantActionArrowComposition_base]
    refine (groupoidCompose_arrow_eq _ _ _ _ _
      (by simp only [Category.assoc, G.target_identity, Category.comp_id]) ?_ ?_).trans
        (G.right_identity T (f ≫ equivariantActionArrowBase V) _)
    · rfl
    · exact comp_source_identity_base V f

/-- The composite of an inverse arrow with the arrow is an identity arrow. -/
private theorem equivariantActionArrowComposition_left_inverse {T : Over S}
    (f : T ⟶ equivariantActionArrows V)
    (w : (f ≫ equivariantActionArrowInverse V) ≫ equivariantActionArrowSource V =
      f ≫ equivariantActionArrowTarget V) :
    pullback.lift _ _ w ≫ equivariantActionArrowComposition V =
      f ≫ equivariantActionArrowSource V ≫ equivariantActionArrowIdentity V := by
  refine equivariantActionArrow_ext V _ _ ?_ ?_
  · rw [lift_equivariantActionArrowComposition_target]
    simp only [Category.assoc, equivariantActionArrowInverse_target,
      equivariantActionArrowIdentity_target, Category.comp_id]
  · rw [lift_equivariantActionArrowComposition_base]
    refine (groupoidCompose_arrow_eq _ _ _ _ _
      (by rw [Category.assoc, G.source_inverse]) ?_ ?_).trans
        ((G.left_inverse T (f ≫ equivariantActionArrowBase V) _).trans
          (comp_source_identity_base V f).symm)
    · exact comp_inverse_base V f
    · rfl

/-- The composite of an arrow with its inverse is an identity arrow. -/
private theorem equivariantActionArrowComposition_right_inverse {T : Over S}
    (f : T ⟶ equivariantActionArrows V)
    (w : f ≫ equivariantActionArrowSource V =
      (f ≫ equivariantActionArrowInverse V) ≫ equivariantActionArrowTarget V) :
    pullback.lift _ _ w ≫ equivariantActionArrowComposition V =
      f ≫ equivariantActionArrowTarget V ≫ equivariantActionArrowIdentity V := by
  refine equivariantActionArrow_ext V _ _ ?_ ?_
  · rw [lift_equivariantActionArrowComposition_target]
    simp only [Category.assoc, equivariantActionArrowIdentity_target, Category.comp_id]
  · rw [lift_equivariantActionArrowComposition_base]
    refine (groupoidCompose_arrow_eq _ _ _ _ _
      (by simp only [Category.assoc, G.target_inverse]) ?_ ?_).trans
        ((G.right_inverse T (f ≫ equivariantActionArrowBase V) _).trans
          (comp_target_identity_base V f).symm)
    · rfl
    · exact comp_inverse_base V f

/-- The groupoid scheme attached to an equivariant scheme: its objects are the objects upstairs
and its arrows are the pairs of an object and an arrow of `G` acting on it. -/
@[implicit_reducible]
noncomputable def equivariantActionGroupoid : GroupoidScheme S where
  objects := equivariantObjectOver V
  arrows := equivariantActionArrows V
  source := equivariantActionArrowSource V
  target := equivariantActionArrowTarget V
  comp := equivariantActionArrowComposition V
  identity := equivariantActionArrowIdentity V
  inverse := equivariantActionArrowInverse V
  source_identity := equivariantActionArrowIdentity_source V
  target_identity := equivariantActionArrowIdentity_target V
  source_inverse := equivariantActionArrowInverse_source V
  target_inverse := equivariantActionArrowInverse_target V
  source_comp := equivariantActionArrowComposition_source_eq_snd V
  target_comp := equivariantActionArrowComposition_target V
  left_identity _ f w := by
    exact equivariantActionArrowComposition_left_identity V f w
  right_identity _ f w := by
    exact equivariantActionArrowComposition_right_identity V f w
  left_inverse _ f w := by
    exact equivariantActionArrowComposition_left_inverse V f w
  right_inverse _ f w := by
    exact equivariantActionArrowComposition_right_inverse V f w
  assoc _ f g h wfg wgh w₁ w₂ := by
    refine equivariantActionArrow_ext V _ _ ?_ ?_
    · simp only [lift_equivariantActionArrowComposition_target]
    · simp only [lift_equivariantActionArrowComposition_base]
      exact G.assoc _ _ _ _ _ _ _ _

end AlgebraicGeometry

end
