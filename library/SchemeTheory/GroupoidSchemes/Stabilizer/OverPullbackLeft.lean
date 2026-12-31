/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/OverPullbackLeft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The underlying object of a fibre product formed in an over category

The forgetful functor `CategoryTheory.Over.forget Y` preserves connected limits, so the object
underlying a fibre product formed in `Over Y` is canonically the fibre product of the
underlying objects. The comparison isomorphism and its two projections are recorded here; they
are what lets a statement about a fibre product in `Over Y` be read as a statement about the
ambient category.

## Main definitions

* `AlgebraicGeometry.overPullbackLeftIso` is the comparison isomorphism.

## Main results

* `AlgebraicGeometry.overPullbackLeftIso_hom_fst` and
  `AlgebraicGeometry.overPullbackLeftIso_hom_snd` compute it against the projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {Y : C} [HasPullbacks (Over Y)]
  {X X' Z : Over Y}

/-- The object underlying a fibre product formed in `Over Y` is the fibre product of the
underlying objects. -/
noncomputable def overPullbackLeftIso (f : X ⟶ Z) (g : X' ⟶ Z) :
    (pullback f g).left ≅ pullback f.left g.left :=
  (IsPullback.of_isLimit_cone
    (isLimitOfPreserves (Over.forget Y) (pullback.isLimit f g))).isoPullback

/-- The comparison isomorphism is compatible with the first projection. -/
theorem overPullbackLeftIso_hom_fst (f : X ⟶ Z) (g : X' ⟶ Z) :
    (overPullbackLeftIso f g).hom ≫ pullback.fst f.left g.left =
      (pullback.fst f g).left := by
  unfold overPullbackLeftIso
  exact IsPullback.isoPullback_hom_fst _

/-- The comparison isomorphism is compatible with the second projection. -/
theorem overPullbackLeftIso_hom_snd (f : X ⟶ Z) (g : X' ⟶ Z) :
    (overPullbackLeftIso f g).hom ≫ pullback.snd f.left g.left =
      (pullback.snd f g).left := by
  unfold overPullbackLeftIso
  exact IsPullback.isoPullback_hom_snd _

end AlgebraicGeometry

end
