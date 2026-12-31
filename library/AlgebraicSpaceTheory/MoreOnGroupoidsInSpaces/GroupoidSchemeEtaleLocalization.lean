/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidSchemeEtaleLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Arrows
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Composition
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeRealization
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.Splittings
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.SplittingSituations
public import Preliminaries.Tags.StacksAttribute

/-!
# An open finite subgroupoid is a quasi-splitting at every point

A quasi-splitting of a groupoid in algebraic spaces at a point is an open finite subgroupoid that
contains the identity arrow there ([Stacks, Tag 04RK]).  The last condition holds at every point:
the identity arrow of the subgroupoid is an idempotent arrow of the ambient groupoid with equal
source and target, and such an arrow is the ambient identity.  The étale localization of a groupoid
scheme that makes it quasi-split ([Stacks, Tag 04RW]) uses this for the subgroupoid that the finite
part of the groupoid supplies; it is in
`library/AlgebraicSpaceTheory/MoreOnGroupoidsInSpaces/QuasiSplittingEtaleLocalization.lean`.

## Main results

* `Deformation.GroupoidInFunctors.identity_eq_of_idempotent`: an arrow whose source and target
  are a given object and which is idempotent is the identity arrow at that object.
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.isQuasiSplitAt_of_openFiniteSubgroupoid`: an open
  finite subgroupoid is a quasi-splitting at *every* point of the object space.

## References

* [Stacks Project, Tag 04RK](https://stacks.math.columbia.edu/tag/04RK)
* [Stacks Project, Tag 04RU](https://stacks.math.columbia.edu/tag/04RU)
* [Stacks Project, Tag 04RV](https://stacks.math.columbia.edu/tag/04RV)
* [Stacks Project, Tag 04RW](https://stacks.math.columbia.edu/tag/04RW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace Deformation.GroupoidInFunctors

/-- An arrow of a groupoid in functors whose source and target are both a given object and
which composes with itself to itself is the identity arrow at that object. -/
theorem identity_eq_of_idempotent {J : Type u} [Category.{v} J] (G : GroupoidInFunctors J)
    (T : J) (x : G.Evaluation T) (a : G.arrows.obj T)
    (hs : G.source.app T a = x) (ht : G.target.app T a = x)
    (ha : G.compose T a a (hs.trans ht.symm) = a) : G.identity T x = a := by
  let e := G.evaluationArrowEquiv T x x
  let f : x ⟶ x := e.symm ⟨a, hs, ht⟩
  have hf : (e f).1 = a := congrArg Subtype.val (e.apply_symm_apply _)
  have hff : f ≫ f = f := by
    refine e.injective (Subtype.ext ?_)
    dsimp only [e]
    rw [G.evaluationArrowEquiv_comp]
    simpa only [show (G.evaluationArrowEquiv T x x f).1 = a from hf] using ha
  have hid : f = 𝟙 x := by
    apply (cancel_mono f).1
    simpa using hff
  exact (congrArg (fun g => (e g).1) hid).symm.trans hf

end Deformation.GroupoidInFunctors

namespace AlgebraicGeometry.GroupoidInAlgebraicSpaces

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS}

/-- **An open finite subgroupoid contains the identity arrow at every point of the object
space.**

The identity arrow of the subgroupoid at the point is an arrow of the ambient groupoid with both
endpoints at the point which composes with itself to itself, hence is the ambient identity arrow
there; so the subgroupoid contains it. -/
theorem contains_identityOnPoints_of_openFiniteSubgroupoid
    (G : GroupoidInAlgebraicSpaces C S hS B)
    (H : OpenFiniteSubgroupoid G) (p : Space.points C S hS G.objects.obj) :
    ∃ q : Space.points C S hS H.arrows.toFunctor,
      Space.pointsMap C S hS H.arrows.toFunctor H.arrows.ι q = identityOnPoints G p := by
  let F : Deformation.GroupoidInFunctors ((BigFppfOver C S hS)ᵒᵖ) :=
    { objects := G.objects.obj
      arrows := H.arrows.toFunctor
      source := H.arrows.ι ≫ G.source.hom
      target := H.arrows.ι ≫ G.target.hom
      comp := H.comp
      pointwiseGroupoid := H.pointwiseGroupoid }
  induction p using Quot.inductionOn with | _ p =>
  let T := Opposite.op p.siteObject
  let x : F.Evaluation T := p.value
  let a := F.identity T x
  have hs : G.source.hom.app T a.1 = p.value :=
    (F.evaluationArrowEquiv T x x (𝟙 x)).2.1
  have ht : G.target.hom.app T a.1 = p.value :=
    (F.evaluationArrowEquiv T x x (𝟙 x)).2.2
  have haa : F.compose T a a (hs.trans ht.symm) = a := by
    have hh := F.evaluationArrowEquiv_comp T (𝟙 x) (𝟙 x)
    rw [Category.id_comp] at hh
    exact hh.symm
  have hid : G.toGroupoidInFunctors.identity T p.value = a.1 :=
    Deformation.GroupoidInFunctors.identity_eq_of_idempotent G.toGroupoidInFunctors T
      p.value a.1 hs ht
      ((H.comp_restricts T ⟨(a, a), hs.trans ht.symm⟩).symm.trans
        (congrArg Subtype.val haa))
  refine ⟨Space.FieldValuedPoint.class C S hS H.arrows.toFunctor
    { carrier := p.carrier, field := p.field, contained := p.contained,
      toBase := p.toBase, value := a }, ?_⟩
  exact congrArg (fun v ↦ Space.FieldValuedPoint.class C S hS G.arrows.obj
    { carrier := p.carrier, field := p.field, contained := p.contained,
      toBase := p.toBase, value := v }) hid.symm

/-- An open finite subgroupoid of a groupoid in algebraic spaces is a quasi-splitting at every
point of the object space: it contains the identity arrow there. -/
theorem isQuasiSplitAt_of_openFiniteSubgroupoid (G : GroupoidInAlgebraicSpaces C S hS B)
    (H : OpenFiniteSubgroupoid G) (p : Space.points C S hS G.objects.obj) :
    IsQuasiSplitAt G p :=
  ⟨{ H with
    contains_identity := contains_identityOnPoints_of_openFiniteSubgroupoid G H p }⟩

end AlgebraicGeometry.GroupoidInAlgebraicSpaces

end
