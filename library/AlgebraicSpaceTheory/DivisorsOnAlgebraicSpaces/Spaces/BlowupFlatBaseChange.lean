/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupUniversalLift
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource

/-!
# The blowup of an algebraic space and flat base change

Let `g : X₁ ⟶ X₂` be a flat morphism of algebraic spaces, `Z₂` a closed subspace of `X₂` and `Z₁`
its inverse image in `X₁`. The base change along `g` of the blowup of `X₂` in `Z₂` is the blowup of
`X₁` in `Z₁`.

## Main results

* `AlgebraicGeometry.Space.isBlowupAlong_preimage_of_isPullback_of_isFlat` and
  `AlgebraicGeometry.Space.isBlowupAlong_pullbackFst_of_isFlat`: the statement above for a cartesian
  square and for the fibre product.
* `AlgebraicGeometry.Space.exists_isPullback_blowup_of_isFlat`: the blowups of `X₁` and `X₂` are
  part of a cartesian square.

## References

* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Being an effective Cartier divisor depends only on the underlying subfunctor. -/
theorem isEffectiveCartierDivisor_of_subfunctor_eq {W : AlgebraicSpaces B S hS}
    {D D' : ClosedSubspaces B S hS W.1} (h : D.1 = D'.1)
    (hD : IsEffectiveCartierDivisor B S hS W D') :
    IsEffectiveCartierDivisor B S hS W D := by
  have he : D = D' := Subtype.ext h
  rw [he]
  exact hD

/-- The inverse image along a composite is the iterated inverse image. -/
private theorem preimageClosedSubspace_comp {X Y W : AlgebraicSpaces B S hS}
    (a : W ⟶ Y) (u : Y ⟶ X) (Z : ClosedSubspaces B S hS X.1) :
    (preimageClosedSubspace (a ≫ u) Z).1 =
      (preimageClosedSubspace a (preimageClosedSubspace u Z)).1 :=
  Subfunctor.preimage_comp Z.1 a.hom u.hom

/-- The inverse images of a closed subspace along the two sides of a commutative square agree. -/
private theorem preimage_eq_preimage_of_comp_eq {X W : AlgebraicSpaces B S hS}
    {Y Y' : AlgebraicSpaces B S hS} (Z : ClosedSubspaces B S hS X.1)
    {a : W ⟶ Y} {u : Y ⟶ X} {a' : W ⟶ Y'} {u' : Y' ⟶ X} (h : a ≫ u = a' ≫ u') :
    (preimageClosedSubspace a (preimageClosedSubspace u Z)).1 =
      (preimageClosedSubspace a' (preimageClosedSubspace u' Z)).1 := by
  rw [← preimageClosedSubspace_comp, ← preimageClosedSubspace_comp, h]

/-- Let `g : X₁ ⟶ X₂` be flat and `b₂ : X₂' ⟶ X₂` the blowup in `Z₂`. In a cartesian square over `g`
and `b₂`, the projection to `X₁` is the blowup of `X₁` in the inverse image of `Z₂`. -/
@[stacks 085S]
theorem isBlowupAlong_preimage_of_isPullback_of_isFlat
    {X₁ X₂ X₂' W : AlgebraicSpaces B S hS} {g : X₁ ⟶ X₂} (hg : IsFlat B S hS g.hom)
    {Z₂ : ClosedSubspaces B S hS X₂.1} {b₂ : X₂' ⟶ X₂}
    (hb₂ : IsBlowupAlong B S hS Z₂ b₂) {q : W ⟶ X₁} {r : W ⟶ X₂'}
    (sq : IsPullback q r g b₂) :
    IsBlowupAlong B S hS (preimageClosedSubspace g Z₂) q := by
  have hr : IsFlat B S hS r.hom :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq hg
  refine isBlowupAlong_of_existsUnique_lift ?_ ?_
  · refine isEffectiveCartierDivisor_of_subfunctor_eq
      (preimage_eq_preimage_of_comp_eq Z₂ sq.w) ?_
    exact isPullbackDefined_of_isFlat B S hS r (preimageClosedSubspace b₂ Z₂)
      hb₂.isPullbackDefined hr
  · intro Y y hy
    have hy₂ : IsPullbackDefined B S hS (y ≫ g) Z₂ :=
      isEffectiveCartierDivisor_of_subfunctor_eq (preimageClosedSubspace_comp y g Z₂) hy
    obtain ⟨l, hl, hlu⟩ := hb₂.existsUnique_lift (y ≫ g) hy₂
    refine ⟨sq.lift y l hl.symm, sq.lift_fst y l hl.symm, fun m hm ↦ ?_⟩
    refine sq.hom_ext ?_ ?_
    · rw [sq.lift_fst, hm]
    · rw [sq.lift_snd]
      refine hlu (m ≫ r) ?_
      change (m ≫ r) ≫ b₂ = y ≫ g
      rw [Category.assoc, ← sq.w, ← Category.assoc, hm]

/-- Let `g : X₁ ⟶ X₂` be flat and `b₂ : X₂' ⟶ X₂` the blowup in `Z₂`. The projection
`X₁ ×_{X₂} X₂' ⟶ X₁` is the blowup of `X₁` in the inverse image of `Z₂`. -/
@[stacks 085S]
theorem isBlowupAlong_pullbackFst_of_isFlat
    {X₁ X₂ X₂' : AlgebraicSpaces B S hS} {g : X₁ ⟶ X₂} (hg : IsFlat B S hS g.hom)
    {Z₂ : ClosedSubspaces B S hS X₂.1} {b₂ : X₂' ⟶ X₂}
    (hb₂ : IsBlowupAlong B S hS Z₂ b₂) :
    IsBlowupAlong B S hS (preimageClosedSubspace g Z₂) (pullback.fst g b₂) :=
  isBlowupAlong_preimage_of_isPullback_of_isFlat hg hb₂ (IsPullback.of_hasPullback g b₂)

/-- Let `g : X₁ ⟶ X₂` be flat, `b₂ : X₂' ⟶ X₂` the blowup in `Z₂` and `b₁ : X₁' ⟶ X₁` the blowup in
the inverse image of `Z₂`. There is a morphism `X₁' ⟶ X₂'` that makes the square over `g`
cartesian. -/
@[stacks 085S]
theorem exists_isPullback_blowup_of_isFlat
    {X₁ X₂ X₁' X₂' : AlgebraicSpaces B S hS} {g : X₁ ⟶ X₂} (hg : IsFlat B S hS g.hom)
    {Z₂ : ClosedSubspaces B S hS X₂.1} {b₂ : X₂' ⟶ X₂}
    (hb₂ : IsBlowupAlong B S hS Z₂ b₂) {b₁ : X₁' ⟶ X₁}
    (hb₁ : IsBlowupAlong B S hS (preimageClosedSubspace g Z₂) b₁) :
    ∃ m : X₁' ⟶ X₂', IsPullback b₁ m g b₂ := by
  obtain ⟨e, he⟩ := hb₁.exists_iso (isBlowupAlong_pullbackFst_of_isFlat hg hb₂)
  refine ⟨e.hom ≫ pullback.snd g b₂, IsPullback.of_iso_pullback ⟨?_⟩ e he rfl⟩
  rw [← he, Category.assoc, Category.assoc, pullback.condition]

end AlgebraicGeometry.Space

end
