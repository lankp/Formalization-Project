/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/RestrictionRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import Preliminaries.Tags.StacksAttribute

/-!
# Restricting a groupoid and its relation

Restricting groupoid schemes and restricting (pre-)equivalence relations agree via the
constructions of Tags 0232 and 0233.  Restricting a groupoid scheme and then taking its
pre-relation gives the restriction of its pre-relation, and restricting an equivalence relation
and then taking its groupoid scheme gives the restriction of its groupoid scheme, as groupoid
schemes.

## Main definitions

* `AlgebraicGeometry.restrictionIso` is the canonical identification of the arrow scheme of the
  restricted groupoid with the arrow scheme of the restricted pre-relation.

## Main results

* `AlgebraicGeometry.restrictionIso_relation` and `AlgebraicGeometry.restrictionIso_arrows`
  identify the two projections of the comparison, and `AlgebraicGeometry.restrictionIso_unique`
  characterizes the comparison by them.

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

/-- The canonical map from the restricted groupoid's arrow scheme to the restricted relation's
arrow scheme. -/
noncomputable def restrictionIsoHom {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) :
    restrictionArrows G g ⟶
      PreRelation.restriction (groupoidPreRelation G) g :=
  pullback.lift
    (prod.lift (restrictionTarget G g) (restrictionSource G g))
    (restrictionArrowsToArrows G g) (by
      have ht : restrictionTarget G g ≫ g =
          restrictionArrowsToArrows G g ≫ G.target := by
        simpa only [restrictionTarget, restrictionArrowsToArrows,
          restrictionArrows, ← Category.assoc] using
          congrArg (fun h => pullback.fst (pullback.snd g G.target)
            (pullback.fst G.source g) ≫ h)
            (pullback.condition (f := g) (g := G.target))
      have hs : restrictionSource G g ≫ g =
          restrictionArrowsToArrows G g ≫ G.source := by
        simpa only [restrictionSource, restrictionArrowsToArrows,
          restrictionArrows, ← Category.assoc] using
          (show (pullback.snd (pullback.snd g G.target)
              (pullback.fst G.source g) ≫ pullback.snd G.source g) ≫ g =
              (pullback.fst (pullback.snd g G.target)
                (pullback.fst G.source g) ≫ pullback.snd g G.target) ≫ G.source from by
            calc
              _ = (pullback.snd (pullback.snd g G.target)
                    (pullback.fst G.source g) ≫ pullback.fst G.source g) ≫ G.source := by
                  simpa only [← Category.assoc] using
                    congrArg (fun h => pullback.snd (pullback.snd g G.target)
                      (pullback.fst G.source g) ≫ h)
                      (pullback.condition (f := G.source) (g := g)).symm
              _ = _ := by
                  simpa only [← Category.assoc] using
                    congrArg (fun h => h ≫ G.source)
                      (pullback.condition (f := pullback.snd g G.target)
                        (g := pullback.fst G.source g)).symm)
      simp only [groupoidPreRelation, prod.lift_map, prod.comp_lift,
        ht, hs])

/-- The inverse map from the restricted relation's arrow scheme to the restricted groupoid's
arrow scheme. -/
noncomputable def restrictionIsoInv {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) :
    PreRelation.restriction (groupoidPreRelation G) g ⟶
      restrictionArrows G g :=
  pullback.lift
    (pullback.lift
      (pullback.fst (prod.map g g) (groupoidPreRelation G) ≫ prod.fst)
      (pullback.snd (prod.map g g) (groupoidPreRelation G))
      (by
        simpa only [groupoidPreRelation, Category.assoc,
          prod.map_fst, prod.lift_fst] using
          (pullback.condition_assoc (f := prod.map g g)
            (g := groupoidPreRelation G) prod.fst)))
    (pullback.lift
      (pullback.snd (prod.map g g) (groupoidPreRelation G))
      (pullback.fst (prod.map g g) (groupoidPreRelation G) ≫ prod.snd)
      (by
        simpa only [groupoidPreRelation, Category.assoc,
          prod.map_snd, prod.lift_snd] using
          (pullback.condition_assoc (f := prod.map g g)
            (g := groupoidPreRelation G) prod.snd).symm))
    (by simp only [pullback.lift_snd, pullback.lift_fst])

/-- The groupoid restriction and the restriction of its associated pre-equivalence relation have
canonically isomorphic arrow schemes. -/
noncomputable def restrictionIso {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) :
    restrictionArrows G g ≅
      PreRelation.restriction (groupoidPreRelation G) g := by
  refine ⟨restrictionIsoHom G g, restrictionIsoInv G g, ?_, ?_⟩
  all_goals repeat' (first | apply pullback.hom_ext | apply prod.hom_ext)
  all_goals simp only [restrictionArrows, PreRelation.restriction,
    Category.assoc, restrictionIsoInv, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, restrictionIsoHom,
    prod.lift_fst, prod.lift_snd,
    prod.comp_lift, groupoidPreRelation, restrictionTarget,
    restrictionSource, restrictionArrowsToArrows,
    pullback.condition, Category.id_comp]

/-- Under the canonical comparison, the restricted relation map is the pair of target and source
maps of the restricted groupoid. -/
theorem restrictionIso_relation {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) :
    (restrictionIso G g).hom ≫
        PreRelation.restrict (groupoidPreRelation G) g =
      prod.lift (restrictionTarget G g) (restrictionSource G g) := by
  change restrictionIsoHom G g ≫ _ = _
  exact pullback.lift_fst _ _ _

end AlgebraicGeometry

end
