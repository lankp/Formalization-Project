/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/RestrictionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Restriction
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.InducedCategory
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Arrows
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Composition
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.EquivalenceRelationGroupoid
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits

/-!
# Restricting a groupoid and restricting its relation agree

This is **Stacks 044D**: the restriction of groupoids in algebraic spaces (**Stacks 044C**) and the
restriction of (pre-)equivalence relations (**Stacks 043D**) agree via the constructions of
**Stacks 043X** and **Stacks 043Y**. Let `B` be an algebraic space over `S` and let
`g : U' ⟶ U` be a morphism of algebraic spaces.

1. For a groupoid `G = (U, R, s, t, c)` in algebraic spaces over `B`, the pre-relation
   `(t', s') : R' ⟶ U' ×_B U'` of the restriction `G|_{U'}`, whose arrow space is
   `R' = U' ×_{g, U, t} R ×_{s, U, g} U'`, is the restriction along `g` of the pre-relation
   `(t, s) : R ⟶ U ×_B U` of `G`: `R' = (U' ×_B U') ×_{U ×_B U} R`.
2. For an equivalence relation `j : R ⟶ U ×_B U` of algebraic spaces over `B`, the groupoid in
   algebraic spaces of the restricted equivalence relation `j|_{U'}` is the restriction to `U'` of
   the groupoid in algebraic spaces of `j`.

## Main results

* `CategoryTheory.Limits.isPullback_prodLift_of_isPullback`: three iterated cartesian squares
  assemble into one cartesian square over a self-product.

## Implementation notes

The pre-relation of **Stacks 043C** attached to a groupoid in algebraic spaces lives in the slice
`CategoryTheory.Over B.obj` of presheaves on the big fppf site, which is where
`AlgebraicGeometry.Space.groupoidPreRelation`, the restriction
`AlgebraicGeometry.Space.PreRelation.restriction` of **Stacks 043D** and the groupoid
`AlgebraicGeometry.Space.groupoidOfIsEquivalenceRelation` of **Stacks 043Y** are all stated; the
arrow space of the restricted groupoid is built in the category of algebraic spaces. The four
`…Over` declarations below read the arrow space of the restriction and its three structure
morphisms as an object and three morphisms of that slice.

The cartesian square itself is an instance of `isPullback_prodLift_of_isPullback`, which says in
any category with binary products that if `A = U' ×_{g, U, t} R`, `D = R ×_{s, U, g} U'` and
`P = A ×_R D`, then `P` is the fibre product of `prod.map g g` and `prod.lift t s`. The three
hypotheses hold in the slice because `CategoryTheory.Over.forget` creates connected limits and is
faithful, so a square of the slice is cartesian as soon as the underlying square of presheaves
is, and the underlying squares are the defining ones of the three chosen presheaf fibre products.

The source writes the arrow spaces as equal fibre products. Since fibre products are chosen
objects in Lean, both comparisons are isomorphisms: of arrow spaces commuting with the maps to
`U' ×_B U'` and to `R` in the first part, and of groupoids in algebraic spaces, the identity on
objects and commuting with the maps of arrows to `R`, in the second. These compatibilities
determine each isomorphism uniquely.

## References

* [Stacks Project, Tag 043C](https://stacks.math.columbia.edu/tag/043C)
* [Stacks Project, Tag 043D](https://stacks.math.columbia.edu/tag/043D)
* [Stacks Project, Tag 043X](https://stacks.math.columbia.edu/tag/043X)
* [Stacks Project, Tag 043Y](https://stacks.math.columbia.edu/tag/043Y)
* [Stacks Project, Tag 044B](https://stacks.math.columbia.edu/tag/044B)
* [Stacks Project, Tag 044C](https://stacks.math.columbia.edu/tag/044C)
* [Stacks Project, Tag 044D](https://stacks.math.columbia.edu/tag/044D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits

/-- Three iterated cartesian squares assemble into one cartesian square over a self-product: if
`A` is the fibre product of `g : U' ⟶ U` and `t : R ⟶ U`, if `D` is the fibre product of
`s : R ⟶ U` and `g`, and if `P` is the fibre product of `A` and `D` over `R`, then `P` is the
fibre product of `prod.map g g : U' ⨯ U' ⟶ U ⨯ U` and `prod.lift t s : R ⟶ U ⨯ U`. -/
@[ega "I 5.3.5" "special case"]
theorem isPullback_prodLift_of_isPullback {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {R U U' A D P : C} {t s : R ⟶ U} {g : U' ⟶ U}
    {a₁ : A ⟶ U'} {a₂ : A ⟶ R} (ha : IsPullback a₁ a₂ g t)
    {d₁ : D ⟶ R} {d₂ : D ⟶ U'} (hd : IsPullback d₁ d₂ s g)
    {p₁ : P ⟶ A} {p₂ : P ⟶ D} (hp : IsPullback p₁ p₂ a₂ d₁) :
    IsPullback (prod.lift (p₁ ≫ a₁) (p₂ ≫ d₂)) (p₁ ≫ a₂) (prod.map g g) (prod.lift t s) := by
  have hsnd : (p₂ ≫ d₂) ≫ g = (p₁ ≫ a₂) ≫ s := by
    rw [Category.assoc, ← hd.w, hp.w]; simp [Category.assoc]
  have hw : prod.lift (p₁ ≫ a₁) (p₂ ≫ d₂) ≫ prod.map g g = (p₁ ≫ a₂) ≫ prod.lift t s :=
    prod.hom_ext (by simpa [Category.assoc] using congrArg (p₁ ≫ ·) ha.w)
      (by simpa [Category.assoc] using hsnd)
  have key : ∀ c : PullbackCone (prod.map g g) (prod.lift t s),
      ((c.fst ≫ prod.fst) ≫ g = c.snd ≫ t) ∧ (c.snd ≫ s = (c.fst ≫ prod.snd) ≫ g) := by
    intro c
    refine ⟨?_, ?_⟩
    · simpa [Category.assoc] using congrArg (· ≫ prod.fst) c.condition
    · simpa [Category.assoc] using (congrArg (· ≫ prod.snd) c.condition).symm
  have mid : ∀ c : PullbackCone (prod.map g g) (prod.lift t s),
      ha.lift (c.fst ≫ prod.fst) c.snd (key c).1 ≫ a₂ =
        hd.lift c.snd (c.fst ≫ prod.snd) (key c).2 ≫ d₁ :=
    fun c => (ha.lift_snd _ _ _).trans (hd.lift_fst _ _ _).symm
  let lift : ∀ c : PullbackCone (prod.map g g) (prod.lift t s), c.pt ⟶ P := fun c =>
    hp.lift (ha.lift (c.fst ≫ prod.fst) c.snd (key c).1)
      (hd.lift c.snd (c.fst ≫ prod.snd) (key c).2) (mid c)
  have hfst : ∀ c, lift c ≫ p₁ ≫ a₁ = c.fst ≫ prod.fst := fun c => by
    rw [← Category.assoc, hp.lift_fst, ha.lift_fst]
  have hsnd' : ∀ c, lift c ≫ p₂ ≫ d₂ = c.fst ≫ prod.snd := fun c => by
    rw [← Category.assoc, hp.lift_snd, hd.lift_snd]
  have harr : ∀ c, lift c ≫ p₁ ≫ a₂ = c.snd := fun c => by
    rw [← Category.assoc, hp.lift_fst, ha.lift_snd]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw lift (fun c => ?_)
    (fun c => harr c) (fun c m hm₁ hm₂ => ?_))
  · exact prod.hom_ext (by simpa [Category.assoc] using hfst c)
      (by simpa [Category.assoc] using hsnd' c)
  · have hm₁f : m ≫ p₁ ≫ a₁ = c.fst ≫ prod.fst := by
      simpa [Category.assoc] using congrArg (· ≫ prod.fst) hm₁
    have hm₁s : m ≫ p₂ ≫ d₂ = c.fst ≫ prod.snd := by
      simpa [Category.assoc] using congrArg (· ≫ prod.snd) hm₁
    refine hp.hom_ext (ha.hom_ext ?_ ?_) (hd.hom_ext ?_ ?_)
    · simpa only [Category.assoc] using hm₁f.trans (hfst c).symm
    · simpa only [Category.assoc] using hm₂.trans (harr c).symm
    · rw [Category.assoc, Category.assoc, ← hp.w, ← Category.assoc, ← Category.assoc]
      simpa only [Category.assoc] using hm₂.trans (harr c).symm
    · simpa only [Category.assoc] using hm₁s.trans (hsnd' c).symm

end CategoryTheory.Limits

end
