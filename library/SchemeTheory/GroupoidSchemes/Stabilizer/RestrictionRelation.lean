/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/RestrictionRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction

/-!
# Restricting a groupoid and its relation

The restriction of a groupoid scheme and the restriction of its pre-relation have the same arrow
scheme, compatibly with source and target.

## Main definitions

* `AlgebraicGeometry.restrictionIso`: the isomorphism of arrow schemes.

## Main results

* `AlgebraicGeometry.restrictionIso_relation`: its compatibility with source and target.

## References

* [Stacks Project, Tag 0232](https://stacks.math.columbia.edu/tag/0232)
* [Stacks Project, Tag 0233](https://stacks.math.columbia.edu/tag/0233)
* [Stacks Project, Tag 02VB](https://stacks.math.columbia.edu/tag/02VB)
* [Stacks Project, Tag 02VD](https://stacks.math.columbia.edu/tag/02VD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- The arrow scheme of the restriction of a groupoid scheme is the arrow scheme of the restriction
of its pre-relation. -/
noncomputable def restrictionIso {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) :
    restrictionArrows G g ≅ PreRelation.restriction (groupoidPreRelation G) g where
  hom := pullback.lift (prod.lift (restrictionTarget G g) (restrictionSource G g))
    (restrictionArrowsToArrows G g) (by
      simp only [groupoidPreRelation, prod.lift_map, prod.comp_lift,
        ← GroupoidScheme.restriction_condition' G g, GroupoidScheme.restriction_condition G g])
  inv := GroupoidScheme.restrictionLift G g
    (pullback.snd (prod.map g g) (groupoidPreRelation G))
    (pullback.fst (prod.map g g) (groupoidPreRelation G) ≫ prod.snd)
    (pullback.fst (prod.map g g) (groupoidPreRelation G) ≫ prod.fst)
    (by simpa only [groupoidPreRelation, Category.assoc, prod.map_snd, prod.lift_snd] using
      pullback.condition_assoc (f := prod.map g g) (g := groupoidPreRelation G) prod.snd)
    (by simpa only [groupoidPreRelation, Category.assoc, prod.map_fst, prod.lift_fst] using
      pullback.condition_assoc (f := prod.map g g) (g := groupoidPreRelation G) prod.fst)
  hom_inv_id := by
    refine GroupoidScheme.restriction_hom_ext G g _ _ ?_ ?_ ?_ <;> simp
  inv_hom_id := by
    refine pullback.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
      simp [PreRelation.restriction]

/-- Under the canonical comparison, the restricted relation map is the pair of target and source
maps of the restricted groupoid. -/
theorem restrictionIso_relation {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) :
    (restrictionIso G g).hom ≫
        PreRelation.restrict (groupoidPreRelation G) g =
      prod.lift (restrictionTarget G g) (restrictionSource G g) :=
  pullback.lift_fst _ _ _

end AlgebraicGeometry

end
