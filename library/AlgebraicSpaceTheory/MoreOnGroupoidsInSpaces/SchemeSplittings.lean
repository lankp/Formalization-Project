/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/SchemeSplittings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Pullback

/-!
# Splittings of a groupoid scheme at a point of its object scheme

An *open finite subgroupoid* of a groupoid scheme `(U, R, s, t, c)` is a groupoid scheme on the
same object scheme `U` whose arrow scheme is an open subscheme `P ⊆ R`, whose source and target
are the restrictions `s|_P`, `t|_P` of `s` and `t`, whose composition is the restriction of `c`,
and whose restricted source and target are finite.  Such a subgroupoid is a *quasi-splitting*
of `R` over a point `u` of `U` when it contains the identity arrow `e(u)` ([Stacks, Tag 04RK]).

## Main definitions

* `DCAG.Groupoids.GroupoidScheme.OpenFiniteSubgroupoid`: an open finite subgroupoid of a groupoid
  scheme.
* `DCAG.Groupoids.GroupoidScheme.QuasiSplitting` and
  `DCAG.Groupoids.GroupoidScheme.IsQuasiSplitAt`: a quasi-splitting of a groupoid scheme over
  a point of its object scheme, and the assertion that one exists.

## Main results

* `DCAG.Groupoids.GroupoidScheme.OpenFiniteSubgroupoid.toQuasiSplitting`: an open finite subgroupoid
  is a quasi-splitting over *every* point of the object scheme.

## Implementation notes

The notion for a groupoid in algebraic spaces is
`AlgebraicGeometry.GroupoidInAlgebraicSpaces.QuasiSplitting`. An open finite subgroupoid of the
restriction of the represented groupoid in algebraic spaces gives one of the restricted groupoid
scheme, by `DCAG.Groupoids.GroupoidScheme.nonempty_openFiniteSubgroupoid_of_realization`.

The subgroupoid is a groupoid scheme in its own right, with a morphism
`DCAG.Groupoids.GroupoidScheme.Hom` into the ambient groupoid whose map on objects is the identity
of `U` and whose map on arrows is an open immersion. The equality of object schemes is a field and
is transported with `CategoryTheory.eqToHom`, as in `AlgebraicGeometry.GroupoidScheme.Restriction`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids.GroupoidScheme

variable {S : Scheme.{u}}

/-- Transporting a point of a scheme over `S` along an equality of objects of `Over S` and back
again returns the point. -/
theorem over_eqToHom_apply_symm {X Y : Over S} (h : X = Y) (y : Y.left) :
    (eqToHom h).left.base ((eqToHom h.symm).left.base y) = y := by
  cases h
  rfl

/-- An open subscheme of the arrow scheme of a groupoid scheme which is itself a groupoid scheme
on the ambient object scheme, with the restricted source and target morphisms finite and with
composition the restriction of the ambient composition.

This is conditions (a) and (b) shared by the three splittings of **Stacks 04RK**, read for a
groupoid scheme. -/
@[stacks 04RK "conditions (a) and (b) on the open subscheme, for a groupoid scheme"]
structure OpenFiniteSubgroupoid (G : GroupoidScheme S) where
  /-- The subgroupoid `(U, P, s|_P, t|_P, c|_{P ×_{s, U, t} P})`. -/
  subgroupoid : GroupoidScheme S
  /-- Its scheme of objects is the ambient scheme of objects. -/
  objects_eq : subgroupoid.objects = G.objects
  /-- The inclusion of the subgroupoid into the ambient groupoid.  Its two compatibilities say
  that the source and target of the subgroupoid are the restrictions of the ambient ones, and
  its compatibility with composition says that the composition of the subgroupoid is the
  restriction of the ambient composition. -/
  inclusion : Hom subgroupoid G
  /-- The inclusion is the identity on objects. -/
  mapObjects_eq : inclusion.mapObjects = eqToHom objects_eq
  /-- The scheme of arrows of the subgroupoid is an open subscheme of the ambient scheme of
  arrows. -/
  arrows_open : IsOpenImmersion inclusion.mapArrows.left
  /-- The restricted source morphism `s|_P` is finite. -/
  source_finite : IsFinite subgroupoid.source.left
  /-- The restricted target morphism `t|_P` is finite. -/
  target_finite : IsFinite subgroupoid.target.left

/-- A quasi-splitting of a groupoid scheme over a point `u` of its object scheme: an open finite
subgroupoid whose scheme of arrows contains the identity arrow `e(u)`. -/
@[stacks 04RK "part (3), for a groupoid scheme: a quasi-splitting of R over u"]
structure QuasiSplitting (G : GroupoidScheme S) (u : G.objects.left) extends
    OpenFiniteSubgroupoid G where
  /-- The identity arrow at `u` lies in the subgroupoid.  The source records that this condition
  is implied by the previous ones. -/
  contains_identity : ∃ p : subgroupoid.arrows.left,
    inclusion.mapArrows.left.base p = G.identity.left.base u

/-- A groupoid scheme is *quasi-split* over a point of its object scheme when a quasi-splitting
there exists. -/
@[stacks 04RK "part (3), for a groupoid scheme: R is quasi-split over u"]
abbrev IsQuasiSplitAt (G : GroupoidScheme S) (u : G.objects.left) : Prop :=
  Nonempty (QuasiSplitting G u)

/-- **An open finite subgroupoid is a quasi-splitting at every point** ([Stacks, Tag 04RK],
footnote). An open finite subgroupoid of a groupoid scheme contains the identity arrow at every
point of the object scheme, because the inclusion is a morphism of groupoid schemes which is the
identity on objects, and so carries the identity section of the subgroupoid to that of the ambient
groupoid. -/
@[stacks 04RK "the footnote to part (3): condition (c) follows from condition (a)"]
def OpenFiniteSubgroupoid.toQuasiSplitting {G : GroupoidScheme S} (P : OpenFiniteSubgroupoid G)
    (u : G.objects.left) : QuasiSplitting G u where
  toOpenFiniteSubgroupoid := P
  contains_identity := by
    refine ⟨P.subgroupoid.identity.left.base ((eqToHom P.objects_eq.symm).left.base u), ?_⟩
    have h := congrArg
      (fun f : P.subgroupoid.objects ⟶ G.arrows =>
        f.left.base ((eqToHom P.objects_eq.symm).left.base u))
      P.inclusion.map_identity
    simp only [Over.comp_left, Scheme.Hom.comp_apply, P.mapObjects_eq,
      over_eqToHom_apply_symm] at h
    exact h.symm

end DCAG.Groupoids.GroupoidScheme

end
