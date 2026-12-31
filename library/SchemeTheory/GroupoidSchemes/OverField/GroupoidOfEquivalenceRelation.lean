/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/GroupoidOfEquivalenceRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Pullback
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations

/-!
# Groupoid schemes and equivalence relations

The target and source maps of a groupoid scheme determine a morphism from its scheme of arrows
to the product of its scheme of objects with itself, and that pre-relation is a pre-equivalence
relation.  Conversely an equivalence relation on a scheme over a base scheme has a unique
extension to a groupoid scheme: reflexivity gives identity arrows, symmetry gives inverses and
transitivity gives composition.

## Main definitions

* `AlgebraicGeometry.groupoidPreRelation` is the pre-relation given by the target and source
  maps of a groupoid scheme.
* `AlgebraicGeometry.ExtendsRelation` records that a groupoid scheme has the prescribed schemes
  of objects and arrows and the prescribed source and target maps.
* `AlgebraicGeometry.groupoidSchemeOfIsEquivalenceRelation` is the canonical groupoid scheme
  extending an equivalence relation.

## Main results

* `AlgebraicGeometry.groupoidPreRelation_isPreEquivalenceRelation` states that the pre-relation
  of a groupoid scheme is a pre-equivalence relation.
* `AlgebraicGeometry.existsUnique_groupoidScheme_of_isEquivalenceRelation` states that an
  equivalence relation extends uniquely to a groupoid scheme.
* `AlgebraicGeometry.groupoidSchemeOfIsEquivalenceRelation_extendsRelation` identifies the
  canonical groupoid scheme with the given relation.

## References

* [Stacks Project, Tag 0232](https://stacks.math.columbia.edu/tag/0232)
* [Stacks Project, Tag 0233](https://stacks.math.columbia.edu/tag/0233)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

namespace AlgebraicGeometry

universe u

/-- The pre-relation on the objects of a groupoid scheme defined by its target and source
maps. -/
noncomputable abbrev groupoidPreRelation {S : Scheme.{u}} (G : GroupoidScheme S) :
    PreRelation G.arrows G.objects :=
  prod.lift G.target G.source

/-- The target map of the pre-relation attached to a groupoid scheme is its target map. -/
theorem GroupoidScheme.groupoidPreRelation_target {S : Scheme.{u}} (K : GroupoidScheme S) :
    (groupoidPreRelation K).target = K.target := prod.lift_fst _ _

/-- The source map of the pre-relation attached to a groupoid scheme is its source map. -/
theorem GroupoidScheme.groupoidPreRelation_source {S : Scheme.{u}} (K : GroupoidScheme S) :
    (groupoidPreRelation K).source = K.source := prod.lift_snd _ _

/-- The pre-relation underlying a groupoid scheme is a pre-equivalence relation. -/
@[stacks 0232]
theorem groupoidPreRelation_isPreEquivalenceRelation {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPreEquivalenceRelation (groupoidPreRelation G) := by
  intro T
  suffices h : Equivalence (fun x y : T ⟶ G.objects ↦
      ∃ r : T ⟶ G.arrows, r ≫ G.target = x ∧ r ≫ G.source = y) by
    convert h using 1
    funext x y
    simp [PreRelation.Rel, PreRelation.target, PreRelation.source, groupoidPreRelation]
  constructor
  · intro x
    exact ⟨x ≫ G.identity, by simp [Category.assoc, G.target_identity],
      by simp [Category.assoc, G.source_identity]⟩
  · rintro x y ⟨r, hrx, hry⟩
    exact ⟨r ≫ G.inverse, by simpa [Category.assoc, G.target_inverse] using hry,
      by simpa [Category.assoc, G.source_inverse] using hrx⟩
  · rintro x y z ⟨r, hrx, hry⟩ ⟨q, hqy, hqz⟩
    exact ⟨G.compose r q (by rw [hry, hqy]),
      by simpa [GroupoidScheme.compose, Category.assoc, pullback.lift_fst_assoc,
        G.target_comp] using hrx,
      by simpa [GroupoidScheme.compose, Category.assoc, pullback.lift_snd_assoc,
        G.source_comp] using hqz⟩

variable {S : Scheme.{u}} {R U : Over S}

/-- A groupoid scheme extends a pre-relation when its schemes of objects and arrows are the
ones in the relation and its source and target maps are the two projections of the relation. -/
structure ExtendsRelation (j : PreRelation R U) (G : GroupoidScheme S) : Prop where
  objects_eq : G.objects = U
  arrows_eq : G.arrows = R
  source_eq : eqToHom arrows_eq.symm ≫ G.source ≫ eqToHom objects_eq = j.source
  target_eq : eqToHom arrows_eq.symm ≫ G.target ≫ eqToHom objects_eq = j.target

/-- The groupoid scheme of an equivalence relation: composition is transitivity, the identity is
reflexivity and the inverse is symmetry. -/
private noncomputable def groupoidSchemeOfEquivalenceRelation (j : PreRelation R U)
    (e : EquivalenceRelation j.target j.source) : GroupoidScheme S := by
  refine
    { objects := U
      arrows := R
      source := j.source
      target := j.target
      comp := PullbackCone.IsLimit.lift e.isLimit (pullback.fst _ _) (pullback.snd _ _)
        pullback.condition ≫ e.t
      identity := e.r
      inverse := e.s
      source_identity := e.reflexivity₂
      target_identity := e.reflexivity₁
      source_inverse := e.symmetry₂
      target_inverse := e.symmetry₁
      source_comp := by simp only [Category.assoc, e.transitivity₂,
        PullbackCone.IsLimit.lift_snd_assoc]
      target_comp := by simp only [Category.assoc, e.transitivity₁,
        PullbackCone.IsLimit.lift_fst_assoc]
      left_identity := ?_
      right_identity := ?_
      left_inverse := ?_
      right_inverse := ?_
      assoc := ?_ }
  all_goals
    intros
    apply e.right_cancellation <;>
      simp only [Category.assoc, e.transitivity₁, e.transitivity₂,
        PullbackCone.IsLimit.lift_fst_assoc, PullbackCone.IsLimit.lift_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, e.reflexivity₁, e.reflexivity₂,
        e.symmetry₁, e.symmetry₂, Category.comp_id]

/-- The groupoid scheme of a pre-relation which is an equivalence relation. -/
private noncomputable def groupoidScheme (j : PreRelation R U)
    [IsEquivalenceRelation j.target j.source] : GroupoidScheme S :=
  groupoidSchemeOfEquivalenceRelation j
    (Classical.choice IsEquivalenceRelation.nonempty_equivalenceRelation)

/-- A groupoid scheme whose target and source form an equivalence relation is determined by them. -/
private theorem ext_of_isEquivalenceRelation {G H : GroupoidScheme S}
    [IsEquivalenceRelation G.target G.source] (ho : G.objects = H.objects)
    (ha : G.arrows = H.arrows) (hs : G.source = eqToHom ha ≫ H.source ≫ eqToHom ho.symm)
    (ht : G.target = eqToHom ha ≫ H.target ≫ eqToHom ho.symm) : G = H := by
  obtain ⟨⟨e⟩⟩ := ‹IsEquivalenceRelation G.target G.source›
  obtain ⟨_, _, _, _, comp, identity, inverse, hi₁, hi₂, hv₁, hv₂, hc₁, hc₂, _, _, _, _, _⟩ := G
  obtain ⟨_, _, _, _, comp', identity', inverse', hi₁', hi₂', hv₁', hv₂', hc₁', hc₂', _, _, _, _,
    _⟩ := H
  dsimp only at ho ha
  subst ho ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hs ht
  subst hs ht
  obtain rfl : comp = comp' := e.right_cancellation _ _ (hc₂.trans hc₂'.symm) (hc₁.trans hc₁'.symm)
  obtain rfl : identity = identity' :=
    e.right_cancellation _ _ (hi₂.trans hi₂'.symm) (hi₁.trans hi₁'.symm)
  obtain rfl : inverse = inverse' :=
    e.right_cancellation _ _ (hv₂.trans hv₂'.symm) (hv₁.trans hv₁'.symm)
  rfl

/-- An equivalence relation on a scheme over `S` extends in a unique way to a groupoid scheme
over `S`. -/
@[stacks 0233]
theorem existsUnique_groupoidScheme_of_isEquivalenceRelation (j : PreRelation R U)
    [hj : IsEquivalenceRelation j.target j.source] :
    ∃! G : GroupoidScheme S, ExtendsRelation j G := by
  refine ⟨groupoidScheme j, ⟨rfl, rfl, ?_, ?_⟩, fun G hG ↦ ?_⟩
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · have : IsEquivalenceRelation (groupoidScheme j).target (groupoidScheme j).source := hj
    exact (ext_of_isEquivalenceRelation (G := groupoidScheme j) hG.objects_eq.symm
      hG.arrows_eq.symm hG.source_eq.symm hG.target_eq.symm).symm

/-- The canonical groupoid scheme extending an equivalence relation. -/
noncomputable def groupoidSchemeOfIsEquivalenceRelation (j : PreRelation R U)
    [IsEquivalenceRelation j.target j.source] : GroupoidScheme S :=
  Classical.choose (existsUnique_groupoidScheme_of_isEquivalenceRelation j).exists

/-- The canonical groupoid scheme has the prescribed objects, arrows, source, and target.
The four identifications are available as the field projections of this result. -/
theorem groupoidSchemeOfIsEquivalenceRelation_extendsRelation (j : PreRelation R U)
    [IsEquivalenceRelation j.target j.source] :
    ExtendsRelation j (groupoidSchemeOfIsEquivalenceRelation j) :=
  Exists.choose_spec (existsUnique_groupoidScheme_of_isEquivalenceRelation j).exists

end AlgebraicGeometry

end
