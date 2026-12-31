/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/PullbackFullyFaithful/DescentIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackFullyFaithful.GluingAction
public import SchemeTheory.Descent.Scheme.PullbackSquare

/-!
# Morphisms of descent data and the gluing action

A morphism between the objects of two descent data for one morphism `X ⟶ S` is a morphism of descent
data if and only if it commutes with the gluing actions.

## Main definitions

* `AlgebraicGeometry.DescentData.actOnMap`: the base change of a morphism of the objects to the
  fibre products on which the actions are defined.
* `AlgebraicGeometry.DescentData.homOfActOn`, `AlgebraicGeometry.DescentData.isoOfActOn`: the
  morphism and the isomorphism of descent data given by one that commutes with the actions.

## Main results

* `AlgebraicGeometry.DescentData.PullbackFunctor.actOn_objIso_fst`: the action of a pulled-back
  descent datum.

## References

* [Stacks Project, Tag 023Y](https://stacks.math.columbia.edu/tag/023Y)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.DescentData

open CategoryTheory Limits

variable {S X : Scheme.{u}} {a : X ⟶ S}

section ActOnMap

variable {D E : DescentData (fun _ : Unit ↦ a)} (e : D.obj () ⟶ E.obj ())

/-- A morphism of the underlying objects, base changed to the fibre products `V ×_S X` on which
the gluing action lives. -/
def actOnMap : pullback ((D.obj ()).hom ≫ a) a ⟶ pullback ((E.obj ()).hom ≫ a) a :=
  pullback.lift (pullback.fst _ _ ≫ e.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition)

/-- The first projection of `actOnMap e` is the first projection followed by `e.left`. -/
@[reassoc]
lemma actOnMap_fst :
    actOnMap e ≫ pullback.fst ((E.obj ()).hom ≫ a) a =
      pullback.fst ((D.obj ()).hom ≫ a) a ≫ e.left :=
  pullback.lift_fst _ _ _

/-- `actOnMap e` commutes with the second projections to `X`. -/
@[reassoc]
lemma actOnMap_snd :
    actOnMap e ≫ pullback.snd ((E.obj ()).hom ≫ a) a =
      pullback.snd ((D.obj ()).hom ≫ a) a :=
  pullback.lift_snd _ _ _

private lemma sourceMap_eq_actOnMap :
    sourceMap (f := fun _ : Unit ↦ a) (i := ()) e a = actOnMap e := by
  apply pullback.hom_ext <;> simp [actOnMap]

/-- A morphism of descent data commutes with the gluing actions. -/
@[reassoc]
lemma actOn_comp_left (g : D ⟶ E) :
    D.actOn ≫ (g.hom ()).left = actOnMap (g.hom ()) ≫ E.actOn := by
  rw [← sourceMap_eq_actOnMap, actOn, Category.assoc]
  exact (comm_iff.1 (g.comm () ())).symm

/-- A morphism of the schemes over `X` that commutes with the gluing actions is a morphism of
descent data. -/
def homOfActOn (h : D.actOn ≫ e.left = actOnMap e ≫ E.actOn) : D ⟶ E where
  hom _ := e
  comm _ _ := comm_iff.2 <| by
    rw [sourceMap_eq_actOnMap, ← Category.assoc (D.gluingPullbackIso _ _).hom]
    exact h.symm

/-- An isomorphism of the schemes over `X` that commutes with the gluing actions is an isomorphism
of descent data. -/
def isoOfActOn (e : D.obj () ≅ E.obj ())
    (h : D.actOn ≫ e.hom.left = actOnMap e.hom ≫ E.actOn) : D ≅ E :=
  isoMk (fun _ ↦ e) (homOfActOn e.hom h).comm

end ActOnMap

namespace PullbackFunctor

variable {S' X' : Scheme.{u}} {a' : X' ⟶ S'} {h : S' ⟶ S} {f : X' ⟶ X}
  {comm : f ≫ a = a' ≫ h} (P : PullbackFunctor a a' h f comm)
  (D : DescentData (fun _ : Unit ↦ a))

/-- The object isomorphism followed by the second projection to `X'` is the structure morphism of
the pulled-back object. -/
@[reassoc]
lemma objIso_hom_left_snd :
    (P.objIso D).hom.left ≫ pullback.snd (D.obj ()).hom f =
      ((P.functor.obj D).obj ()).hom := by
  rw [← Over.pullback_obj_hom]
  exact Over.w (P.objIso D).hom

/-- The gluing action of a pulled-back descent datum, read through the object isomorphism: it is
the source map of the pullback functor followed by the original action. -/
@[reassoc]
lemma actOn_objIso_fst :
    (P.functor.obj D).actOn ≫ (P.objIso D).hom.left ≫ pullback.fst _ _ =
      P.sourceMap D ≫ D.actOn := by
  simp only [DescentData.actOn, Category.assoc]
  rw [← P.targetMap_snd D, ← Category.assoc, P.gluing D, Category.assoc]

end PullbackFunctor

end AlgebraicGeometry.DescentData
