/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/Relations/PreRelations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Separation.KolmogorovQuotient
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations

/-!
# Equivalence relations: internal characterization, points, and restriction

An internal equivalence relation on a scheme over a base is exactly a monic pre-relation whose
induced relation on `T`-valued points is an equivalence relation for every `T`. A
pre-equivalence relation induces an equivalence relation on the underlying points of the
scheme. A pre-relation can also be restricted along a morphism to the scheme it lives on: the
restriction is the pullback of the pre-relation along the product of the morphism with itself,
and it preserves relations, pre-equivalence relations and equivalence relations.

## Main definitions

* `AlgebraicGeometry.PreRelation.restriction` is the scheme of the restricted pre-relation.
* `AlgebraicGeometry.PreRelation.restrict` is the restricted pre-relation.

## Main results

* `DCAG.Groupoids.isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation` identifies the
  internal and pointwise forms of being an equivalence relation.
* `AlgebraicGeometry.PreRelation.equivalence_sourceTargetRel` states that a pre-equivalence
  relation induces an equivalence relation on points.
* `AlgebraicGeometry.PreRelation.isPreEquivalenceRelation_restrict` and
  `AlgebraicGeometry.PreRelation.isEquivalenceRelation_restrict` say that restriction preserves
  pre-equivalence relations and equivalence relations.

## References

* [Stacks Project, Tag 022P](https://stacks.math.columbia.edu/tag/022P)
* [Stacks Project, Tag 022Q](https://stacks.math.columbia.edu/tag/022Q)
* [Stacks Project, Tag 02V8](https://stacks.math.columbia.edu/tag/02V8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

/-- An internal equivalence relation is monic and induces equivalence relations on points. -/
private theorem mono_and_isPreEquivalenceRelation_of_equivalenceRelation
    {S : AlgebraicGeometry.Scheme.{u}} {R U : Over S} (j : PreRelation R U)
    (e : EquivalenceRelation j.target j.source) : Mono j ∧ IsPreEquivalenceRelation j := by
  refine ⟨⟨fun f g h ↦ e.right_cancellation f g ?_ ?_⟩, fun T ↦ ⟨fun x ↦ ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, h, Category.assoc]
  · rw [← Category.assoc, h, Category.assoc]
  · exact ⟨x ≫ e.r, by rw [Category.assoc, e.reflexivity₁, Category.comp_id],
      by rw [Category.assoc, e.reflexivity₂, Category.comp_id]⟩
  · rintro x y ⟨r, hr₁, hr₂⟩
    exact ⟨r ≫ e.s, by rw [Category.assoc, e.symmetry₁, hr₂],
      by rw [Category.assoc, e.symmetry₂, hr₁]⟩
  · rintro x y z ⟨r, hr₁, hr₂⟩ ⟨r', hr₁', hr₂'⟩
    refine ⟨PullbackCone.IsLimit.lift e.isLimit r r' (hr₂.trans hr₁'.symm) ≫ e.t, ?_, ?_⟩
    · rw [Category.assoc, e.transitivity₁, PullbackCone.IsLimit.lift_fst_assoc, hr₁]
    · rw [Category.assoc, e.transitivity₂, PullbackCone.IsLimit.lift_snd_assoc, hr₂']

/-- An internal equivalence relation is exactly a monic pre-relation whose
relation on `T`-valued points is an equivalence relation for every `T`. -/
theorem isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation
    {S : AlgebraicGeometry.Scheme.{u}} {R U : Over S} (j : PreRelation R U) :
    CategoryTheory.IsEquivalenceRelation j.target j.source ↔
      (CategoryTheory.Mono j ∧ IsPreEquivalenceRelation j) := by
  refine ⟨fun ⟨⟨e⟩⟩ ↦ mono_and_isPreEquivalenceRelation_of_equivalenceRelation j e, ?_⟩
  rintro ⟨_, he⟩
  obtain ⟨r, hr₁, hr₂⟩ := (he U).refl (𝟙 U)
  obtain ⟨s, hs₁, hs₂⟩ := (he R).symm (⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩ :
    j.Rel j.target j.source)
  obtain ⟨t, ht₁, ht₂⟩ := (he (pullback j.source j.target)).trans
    ⟨pullback.fst j.source j.target, rfl, rfl⟩
    ⟨pullback.snd j.source j.target, pullback.condition.symm, rfl⟩
  exact EquivalenceRelation.isEquivalenceRelation
    { right_cancellation := fun _ f g h₁ h₂ ↦ (cancel_mono j).1 (prod.hom_ext
        (by simpa only [Category.assoc] using h₁) (by simpa only [Category.assoc] using h₂))
      r := r
      reflexivity₁ := hr₁
      reflexivity₂ := hr₂
      s := s
      symmetry₁ := hs₁
      symmetry₂ := hs₂
      c := pullback.cone j.source j.target
      isLimit := pullback.isLimit j.source j.target
      t := t
      transitivity₁ := ht₁
      transitivity₂ := ht₂ }

end DCAG.Groupoids

namespace AlgebraicGeometry

add_to_stacks 022Q "the relation on points" Function.SourceTargetRel

variable {S : Scheme.{u}}

namespace PreRelation

/-- Related `T`-valued points have related values at every point of `T`. -/
private lemma sourceTargetRel_of_rel {R U T : Over S} {j : DCAG.Groupoids.PreRelation R U}
    {a b : T ⟶ U} (h : j.Rel a b) (c : T.left) :
    Function.SourceTargetRel j.source.left.base j.target.left.base (a.left c) (b.left c) := by
  obtain ⟨r, rfl, rfl⟩ := h
  exact ⟨r.left c, by simp, by simp⟩

/-- **Stacks Project, Tag 022Q.** A pre-equivalence relation induces an equivalence relation on
the underlying points of the scheme. -/
@[stacks 022Q]
theorem equivalence_sourceTargetRel {R U : Over S} (j : DCAG.Groupoids.PreRelation R U)
    (hj : DCAG.Groupoids.IsPreEquivalenceRelation j) :
    Equivalence (Function.SourceTargetRel j.source.left.base j.target.left.base) := by
  have hself : j.Rel j.target j.source := ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  refine ⟨fun x ↦ sourceTargetRel_of_rel ((hj U).refl (𝟙 U)) x, ?_, ?_⟩
  · rintro _ _ ⟨r, rfl, rfl⟩
    exact sourceTargetRel_of_rel ((hj R).symm hself) r
  · rintro _ _ _ ⟨r₁, rfl, rfl⟩ ⟨r₂, h, rfl⟩
    have hpb := (IsPullback.of_hasPullback j.source j.target).map (Over.forget S)
    obtain ⟨z, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback r₁ r₂ h.symm
    have hrel := (hj _).trans
      (⟨pullback.fst j.source j.target, rfl, rfl⟩ : j.Rel _ (pullback.fst _ _ ≫ j.source))
      ⟨pullback.snd j.source j.target, pullback.condition.symm, rfl⟩
    have h₁ : (pullback.fst j.source j.target).left (hpb.isoPullback.inv z) =
        pullback.fst j.source.left j.target.left z := by
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun f ↦ f z) hpb.isoPullback_inv_fst
    have h₂ : (pullback.snd j.source j.target).left (hpb.isoPullback.inv z) =
        pullback.snd j.source.left j.target.left z := by
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun f ↦ f z) hpb.isoPullback_inv_snd
    simpa [Scheme.Hom.comp_apply, h₁, h₂] using
      sourceTargetRel_of_rel hrel (hpb.isoPullback.inv z)

variable {R U U' : Over S} (j : DCAG.Groupoids.PreRelation R U)

/-- The scheme underlying the restriction of a pre-relation along `g`. -/
noncomputable abbrev restriction (g : U' ⟶ U) : Over S :=
  pullback (prod.map g g) j

/-- The restriction of a pre-relation along `g`. -/
@[stacks 02V8 "the restricted pre-relation",
  stacks 02V9 "the restriction R|_{U'} of a pre-relation along U' -> U"]
noncomputable abbrev restrict (g : U' ⟶ U) :
    DCAG.Groupoids.PreRelation (restriction j g) U' :=
  pullback.fst (prod.map g g) j

add_to_stacks 02V8 "preservation of relations" CategoryTheory.Limits.pullback.fst_of_mono
add_to_ega "I 3.3.12" "more general" CategoryTheory.Limits.pullback.fst_of_mono

/-- Restriction preserves pre-equivalence relations. -/
@[stacks 02V8 "preservation of pre-equivalence relations"]
theorem isPreEquivalenceRelation_restrict (g : U' ⟶ U)
    (hj : DCAG.Groupoids.IsPreEquivalenceRelation j) :
    DCAG.Groupoids.IsPreEquivalenceRelation (restrict j g) := by
  intro T
  have hrel {x y : T ⟶ U'} :
      DCAG.Groupoids.PreRelation.Rel (restrict j g) x y ↔ j.Rel (x ≫ g) (y ≫ g) := by
    constructor
    · rintro ⟨r, rfl, rfl⟩
      refine ⟨r ≫ pullback.snd (prod.map g g) j, ?_, ?_⟩ <;>
        simp [DCAG.Groupoids.PreRelation.target, DCAG.Groupoids.PreRelation.source,
          ← pullback.condition_assoc]
    · rintro ⟨r, hr₁, hr₂⟩
      refine ⟨pullback.lift (prod.lift x y) r (prod.hom_ext ?_ ?_), ?_, ?_⟩
      · simpa using hr₁.symm
      · simpa using hr₂.symm
      · rw [← Category.assoc, pullback.lift_fst, prod.lift_fst]
      · rw [← Category.assoc, pullback.lift_fst, prod.lift_snd]
  exact ⟨fun x ↦ hrel.2 ((hj T).refl _), fun h ↦ hrel.2 ((hj T).symm (hrel.1 h)),
    fun h h' ↦ hrel.2 ((hj T).trans (hrel.1 h) (hrel.1 h'))⟩

/-- Restriction preserves equivalence relations. -/
@[stacks 02V8 "preservation of equivalence relations"]
instance isEquivalenceRelation_restrict (g : U' ⟶ U)
    [hj : CategoryTheory.IsEquivalenceRelation j.target j.source] :
    CategoryTheory.IsEquivalenceRelation (restrict j g).target (restrict j g).source := by
  rw [DCAG.Groupoids.isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation] at hj ⊢
  have : Mono j := hj.1
  exact ⟨inferInstance, isPreEquivalenceRelation_restrict j g hj.2⟩

end PreRelation

end AlgebraicGeometry

namespace DCAG.Groupoids

variable {S : AlgebraicGeometry.Scheme.{u}} {R U U' : Over S} (j : PreRelation R U) (g : U' ⟶ U)

/-- The second projection out of the restriction of a pre-relation along `g` is a morphism of
pre-relations over `g`, on source maps. -/
theorem restrict_pullback_snd_source :
    pullback.snd (prod.map g g) j ≫ j.source =
      (AlgebraicGeometry.PreRelation.restrict j g).source ≫ g := by
  dsimp only [PreRelation.source, AlgebraicGeometry.PreRelation.restrict]
  rw [← Category.assoc, ← pullback.condition, Category.assoc, prod.map_snd, Category.assoc]

/-- The second projection out of the restriction of a pre-relation along `g` is a morphism of
pre-relations over `g`, on target maps. -/
theorem restrict_pullback_snd_target :
    pullback.snd (prod.map g g) j ≫ j.target =
      (AlgebraicGeometry.PreRelation.restrict j g).target ≫ g := by
  dsimp only [PreRelation.target, AlgebraicGeometry.PreRelation.restrict]
  rw [← Category.assoc, ← pullback.condition, Category.assoc, prod.map_fst, Category.assoc]

end DCAG.Groupoids

end
