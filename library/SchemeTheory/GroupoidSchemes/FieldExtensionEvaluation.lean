/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FieldExtensionEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Basic

/-!
# Generalized points of a groupoid scheme, and the squares of its composition diagram

Evaluating a groupoid scheme on a test scheme over the base yields an honest groupoid, whose
objects are the generalized objects and whose arrows are the generalized arrows with prescribed
source and target. The two lower squares and the top triangle (read as a square) of the
composition diagram of a groupoid scheme are cartesian.

## Main definitions

* `DCAG.Groupoids.GroupoidScheme.Evaluation` is the type of generalized objects over a test
  scheme.
* `DCAG.Groupoids.GroupoidScheme.EvaluationHom` is the type of generalized arrows with a
  prescribed source and target.
* `DCAG.Groupoids.GroupoidScheme.evaluationGroupoid` is the resulting groupoid structure.

## Main results

* `DCAG.Groupoids.GroupoidScheme.comp_source_isPullback` says that composition together with
  the second projection exhibits the scheme of composable arrows as the fibre product of the
  source map with itself.
* `DCAG.Groupoids.GroupoidScheme.target_comp_isPullback` says that the first projection
  together with composition exhibits it as the fibre product of the target map with itself.

## References

* [Stacks Project, Tag 0231](https://stacks.math.columbia.edu/tag/0231)
* [Stacks Project, Tag 02YE](https://stacks.math.columbia.edu/tag/02YE)
* [Stacks Project, Tag 04LF](https://stacks.math.columbia.edu/tag/04LF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids.GroupoidScheme

/-- Objects of the groupoid obtained by evaluating a groupoid scheme on a test scheme. -/
@[implicit_reducible]
def Evaluation {S : Scheme.{u}} (G : GroupoidScheme S) (T : Over S) :=
  T ⟶ G.objects

/-- An arrow between two generalized objects is a generalized arrow with the prescribed source
and target. -/
@[ext]
structure EvaluationHom {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (x y : G.Evaluation T) where
  /-- The corresponding generalized arrow of the arrow scheme. -/
  arrow : T ⟶ G.arrows
  /-- The arrow has source `x`. -/
  source_eq : arrow ≫ G.source = x
  /-- The arrow has target `y`. -/
  target_eq : arrow ≫ G.target = y

/-- Evaluation on a test scheme is a groupoid. -/
@[implicit_reducible,
  stacks 0230 "the points of a groupoid scheme over a test scheme form a groupoid"]
noncomputable def evaluationGroupoid {S : Scheme.{u}} (G : GroupoidScheme S) (T : Over S) :
    Groupoid (G.Evaluation T) where
  Hom := G.EvaluationHom
  id x := ⟨x ≫ G.identity, by simp only [Category.assoc, G.source_identity, Category.comp_id],
    by simp only [Category.assoc, G.target_identity, Category.comp_id]⟩
  comp f g := ⟨pullback.lift g.arrow f.arrow (g.source_eq.trans f.target_eq.symm) ≫ G.comp,
    by simp only [Category.assoc, G.source_comp, pullback.lift_snd_assoc, f.source_eq],
    by simp only [Category.assoc, G.target_comp, pullback.lift_fst_assoc, g.target_eq]⟩
  id_comp f := EvaluationHom.ext <| by
    obtain ⟨a, rfl, rfl⟩ := f
    simpa only [Category.assoc] using G.right_identity T a
      (by simp only [Category.assoc, G.target_identity, Category.comp_id])
  comp_id f := EvaluationHom.ext <| by
    obtain ⟨a, rfl, rfl⟩ := f
    simpa only [Category.assoc] using G.left_identity T a
      (by simp only [Category.assoc, G.source_identity, Category.comp_id])
  assoc f g h := EvaluationHom.ext (G.assoc T h.arrow g.arrow f.arrow
    (h.source_eq.trans g.target_eq.symm) (g.source_eq.trans f.target_eq.symm) _ _).symm
  inv f := ⟨f.arrow ≫ G.inverse, by simp only [Category.assoc, G.source_inverse, f.target_eq],
    by simp only [Category.assoc, G.target_inverse, f.source_eq]⟩
  inv_comp f := EvaluationHom.ext <| by
    obtain ⟨a, rfl, rfl⟩ := f
    simpa only [Category.assoc] using G.right_inverse T a
      (by simp only [Category.assoc, G.target_inverse])
  comp_inv f := EvaluationHom.ext <| by
    obtain ⟨a, rfl, rfl⟩ := f
    simpa only [Category.assoc] using G.left_inverse T a
      (by simp only [Category.assoc, G.source_inverse])

/-- The groupoid of generalized points of a groupoid scheme over a test scheme. -/
noncomputable instance {S : Scheme.{u}} (G : GroupoidScheme S) (T : Over S) :
    Groupoid (G.Evaluation T) :=
  G.evaluationGroupoid T

/-- A lift into a pullback equals `x` when its components are those of `x`. -/
private theorem pullback_lift_eq {C : Type*} [Category C] {X Y Z T : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    [HasPullback f g] (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ f = b ≫ g) (x : T ⟶ pullback f g)
    (ha : a = x ≫ pullback.fst f g) (hb : b = x ≫ pullback.snd f g) : pullback.lift a b h = x := by
  subst ha hb
  exact pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- A generalized arrow is determined by a composable arrow on its source side and the composite. -/
private theorem eq_of_lift_comp_eq_left {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    {a a' b : T ⟶ G.arrows} (h : a ≫ G.source = b ≫ G.target) (h' : a' ≫ G.source = b ≫ G.target)
    (e : pullback.lift a b h ≫ G.comp = pullback.lift a' b h' ≫ G.comp) : a = a' := by
  let gr : Groupoid.{u} (T ⟶ G.objects) := G.evaluationGroupoid T
  have ht : a' ≫ G.target = a ≫ G.target := by
    simpa only [Category.assoc, G.target_comp, pullback.lift_fst_assoc] using
      congrArg (· ≫ G.target) e.symm
  let β : (b ≫ G.source : T ⟶ G.objects) ⟶ (b ≫ G.target) := ⟨b, rfl, rfl⟩
  let α : (b ≫ G.target : T ⟶ G.objects) ⟶ (a ≫ G.target) := ⟨a, h, rfl⟩
  let α' : (b ≫ G.target : T ⟶ G.objects) ⟶ (a ≫ G.target) := ⟨a', h', ht⟩
  exact congrArg (fun q ↦ q.arrow)
    ((cancel_epi β).1 (EvaluationHom.ext e : β ≫ α = β ≫ α'))

/-- A generalized arrow is determined by a composable arrow on its target side and the composite. -/
private theorem eq_of_lift_comp_eq_right {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    {a b b' : T ⟶ G.arrows} (h : a ≫ G.source = b ≫ G.target) (h' : a ≫ G.source = b' ≫ G.target)
    (e : pullback.lift a b h ≫ G.comp = pullback.lift a b' h' ≫ G.comp) : b = b' := by
  let gr : Groupoid.{u} (T ⟶ G.objects) := G.evaluationGroupoid T
  have hs : b' ≫ G.source = b ≫ G.source := by
    simpa only [Category.assoc, G.source_comp, pullback.lift_snd_assoc] using
      congrArg (· ≫ G.source) e.symm
  let α : (a ≫ G.source : T ⟶ G.objects) ⟶ (a ≫ G.target) := ⟨a, rfl, rfl⟩
  let β : (b ≫ G.source : T ⟶ G.objects) ⟶ (a ≫ G.source) := ⟨b, rfl, h.symm⟩
  let β' : (b ≫ G.source : T ⟶ G.objects) ⟶ (a ≫ G.source) := ⟨b', hs, h'.symm⟩
  exact congrArg (fun q ↦ q.arrow)
    ((cancel_mono α).1 (EvaluationHom.ext e : β ≫ α = β' ≫ α))

/-- The square formed by composition, the second projection, and two copies of the source map
is a pullback square: a composable pair of arrows is determined by its first member together
with its composite. -/
@[stacks 02YE "the lower-right square",
  stacks 04LF "diagram (04LF): the lower-right square is cartesian",
  stacks 03C6 "the lower composition square of the diagram: top map the composition, \
    verticals the second projection and the source, bottom map the source"]
theorem comp_source_isPullback {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPullback G.comp (pullback.snd G.source G.target) G.source G.source := by
  refine IsPullback.mk' G.source_comp ?_ ?_
  · intro T x y hcomp hsnd
    refine pullback.hom_ext (eq_of_lift_comp_eq_left G (b := x ≫ pullback.snd G.source G.target)
      (by simp only [Category.assoc, pullback.condition])
      (by rw [hsnd, Category.assoc, Category.assoc, pullback.condition]) ?_) hsnd
    rw [pullback_lift_eq _ _ _ x rfl rfl, pullback_lift_eq _ _ _ y rfl hsnd]
    exact hcomp
  · intro T a b hab
    let gr : Groupoid.{u} (T ⟶ G.objects) := G.evaluationGroupoid T
    let β : (a ≫ G.source : T ⟶ G.objects) ⟶ (b ≫ G.target) :=
      { arrow := b, source_eq := hab.symm, target_eq := rfl }
    let α : (a ≫ G.source : T ⟶ G.objects) ⟶ (a ≫ G.target) :=
      { arrow := a, source_eq := rfl, target_eq := rfl }
    refine ⟨pullback.lift (gr.inv β ≫ α).arrow b (gr.inv β ≫ α).source_eq, ?_, ?_⟩
    · change (β ≫ (gr.inv β ≫ α)).arrow = a
      rw [← gr.assoc, gr.comp_inv, gr.id_comp]
    · exact pullback.lift_snd _ _ _

/-- The upper triangle in the composition diagram, viewed as a square with two copies of its
apex, is a pullback square: a pair of arrows with the same target is the same thing as a
composable pair together with its composite. -/
@[stacks 02YE "the upper square",
  stacks 04LF "diagram (04LF): the top triangle, read as a square with two copies of its apex \
    `U` (maps `pr₀`, `c`, and the target map twice), is cartesian"]
theorem target_comp_isPullback {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPullback (pullback.fst G.source G.target) G.comp G.target G.target := by
  refine IsPullback.mk' G.target_comp.symm ?_ ?_
  · intro T x y hfst hcomp
    refine pullback.hom_ext hfst (eq_of_lift_comp_eq_right G
      (a := x ≫ pullback.fst G.source G.target)
      (by simp only [Category.assoc, pullback.condition])
      (by rw [hfst, Category.assoc, Category.assoc, pullback.condition]) ?_)
    rw [pullback_lift_eq _ _ _ x rfl rfl, pullback_lift_eq _ _ _ y hfst rfl]
    exact hcomp
  · intro T a b hab
    let gr : Groupoid.{u} (T ⟶ G.objects) := G.evaluationGroupoid T
    let α : (a ≫ G.source : T ⟶ G.objects) ⟶ (a ≫ G.target) :=
      { arrow := a, source_eq := rfl, target_eq := rfl }
    let β : (b ≫ G.source : T ⟶ G.objects) ⟶ (a ≫ G.target) :=
      { arrow := b, source_eq := rfl, target_eq := hab.symm }
    refine ⟨pullback.lift a (β ≫ gr.inv α).arrow (β ≫ gr.inv α).target_eq.symm, ?_, ?_⟩
    · exact pullback.lift_fst _ _ _
    · change ((β ≫ gr.inv α) ≫ α).arrow = b
      rw [gr.assoc, gr.inv_comp, gr.comp_id]

end DCAG.Groupoids.GroupoidScheme

end
