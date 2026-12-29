/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescentToLimitSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits

/-!
# The two forms of Situation 084R and the passage between them

Situation 084R of the Stacks project fixes a scheme `S`, a directed set `I` with a chosen
element, an inverse system of algebraic spaces over `S` indexed by `I` whose transition
morphisms are affine and whose stages are quasi-compact and quasi-separated, and the limit
`X` of that system. This development carries two renderings of it, which differ only in how
the index set and the limit are presented:

* `AlgebraicGeometry.Space.DescentSituation` takes the index set as a *parameter*, in a
  universe independent of the universe of the site, and carries its own limiting cone
  together with the assertion that the vertex of that cone is an algebraic space.
* `AlgebraicGeometry.Space.LimitSituation` takes the index set as a *field*, necessarily in
  the universe of the site, and is attached to a presheaf `X` given in advance, which it
  asserts to be the limit; it makes no claim that `X` is an algebraic space.

Neither subsumes the other: the first has the freer index universe and the stronger
conclusion about the limit, the second attaches to a presheaf one already has. This file
provides the passage between them in both directions, for an index set in the universe of
the site, where the two are equivalent.

## Main definitions

* `AlgebraicGeometry.Space.DescentSituation.toLimitSituation` reads a descent situation
  whose index set lies in the universe of the site as a limit situation for the vertex of
  its chosen limiting cone.
* `AlgebraicGeometry.Space.LimitSituation.toDescentSituation` reads a limit situation for an
  algebraic space `X` as a descent situation indexed by its index field, the algebraicity of
  `X` being the one piece of data a limit situation does not carry.

## Main results

* `AlgebraicGeometry.Space.DescentSituation.toLimitSituation_cone` and
  `AlgebraicGeometry.Space.DescentSituation.toLimitSituation_isLimitCone`: the limiting cone
  of the limit situation produced from a descent situation, and the proof that it is
  limiting, are the ones the descent situation already carried.
* `AlgebraicGeometry.Space.DescentSituation.isAffineHom_limitCone_π_of_isSiteSmall` is **Stacks
07SF, part
  (1), for a descent situation**: every projection from the limit to a stage is affine, under
  the smallness hypothesis `AlgebraicGeometry.Space.IsSiteSmall` that Stacks 07SF asks for. It
  is the limit situation's `AlgebraicGeometry.Space.LimitSituation.isAffineHom_π` carried
  across the passage.

## Implementation notes

*Why the passage is definitional.* The two structures impose the same conditions on the same
data: the fields `system`, `algebraicSpace`, `transition_affine`, `quasiCompact`,
`quasiSeparated` and `base` of a descent situation have the same types as the fields
`system`, `isAlgebraicSpace`, `transition_affine`, `quasiCompact`, `quasiSeparated` and
`base` of a limit situation once the index field of the latter is set to the index parameter
of the former. The only genuine difference is bundling: a descent situation carries the cone
`limitCone` whose vertex is the limit, whereas a limit situation carries the projections `π`
out of a presheaf fixed in advance. Taking that presheaf to be `limitCone.pt` makes the cone
`AlgebraicGeometry.Space.LimitSituation.cone` the very cone `limitCone`, by the
eta-expansion of a structure, so `isLimit` transfers with no proof and every compatibility
statement below holds by `rfl`.

*The smallness hypothesis.* Constructing the passage asks nothing of the index set; it is
only the consequences of Stacks 07SF that do. The condition used here,
`AlgebraicGeometry.Space.IsSiteSmall` of the inverse system, is the one carried by
`AlgebraicGeometry.Space.LimitSituation.isAffineHom_π` and by Stacks 084T,
`AlgebraicGeometry.Space.DescentSituation.exists_isAbsolutelySeparated_system_obj_of_isSiteSmall`,
and it
transfers across the passage unchanged because the inverse system does: the system field of
`AlgebraicGeometry.Space.DescentSituation.toLimitSituation` is the system of the descent
situation itself. An index set below the cofinality of the site's size cutoff supplies it by
`AlgebraicGeometry.Space.IsSiteSmall.of_lt_cof_op`, the companion bound on the morphism types
that Stacks 07SF also asks for being automatic, a preorder being a thin category; monomorphic
transition morphisms supply it with nothing asked of the index.

*Where this is needed.* Statements about the *sections* of a module on the limit, Stacks 07SI
among them, are stated on a limit situation, because at a free index universe the
scheme-level colimit statement they rest on is false; statements about *descent of properties
to a stage*, Stacks 084T and 07SQ among them, are stated on a descent situation, because only
that structure asserts the limit to be an algebraic space. The passage is what lets a result
of the first kind be consumed by a proof of the second: for `D` a descent situation,
`D.toLimitSituation` is a limit situation for `D.limitCone.pt` and `D.limitAlgebraicSpace` is
exactly the algebraicity hypothesis the first kind of statement takes.

## References

* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 09RH](https://stacks.math.columbia.edu/tag/09RH)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-! ### From a descent situation to a limit situation -/

namespace DescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS hZ I)

/-- **A descent situation indexed in the universe of the site is a limit situation for the
vertex of its chosen limiting cone.** The inverse system, the affineness of its transition
morphisms, the quasi-compactness and quasi-separatedness of its stages and the distinguished
index are carried over unchanged, and the projections of the chosen cone are the projections
of the limit situation.

The assertion of a descent situation that the limit is an algebraic space is not part of a
limit situation and is dropped; it remains available as
`AlgebraicGeometry.Space.DescentSituation.limitAlgebraicSpace`, which is the hypothesis that
the statements made on a limit situation take. -/
def toLimitSituation : LimitSituation B S hS hZ D.limitCone.pt where
  I := I
  system := D.system
  isAlgebraicSpace := D.algebraicSpace
  transition_affine := D.transition_affine
  quasiCompact := D.quasiCompact
  quasiSeparated := D.quasiSeparated
  π := D.limitCone.π
  isLimit := D.isLimit
  base := D.base

/-- The index set of the limit situation of a descent situation is the index parameter. -/
@[simp]
theorem toLimitSituation_I : D.toLimitSituation.I = I := rfl

/-- The inverse system of the limit situation of a descent situation is the inverse system of
the descent situation. -/
@[simp]
theorem toLimitSituation_system : D.toLimitSituation.system = D.system := rfl

/-- The projections of the limit situation of a descent situation are the projections of the
chosen limiting cone of the descent situation. -/
@[simp]
theorem toLimitSituation_π : D.toLimitSituation.π = D.limitCone.π := rfl

/-- The distinguished index of the limit situation of a descent situation is that of the
descent situation. -/
@[simp]
theorem toLimitSituation_base : D.toLimitSituation.base = D.base := rfl

/-- **The limiting cone of the limit situation of a descent situation is the chosen limiting
cone of the descent situation.** No comparison isomorphism intervenes: the cone of a limit
situation is assembled from its vertex and its projections, which here are the vertex and the
projections of `limitCone`. -/
@[simp]
theorem toLimitSituation_cone : D.toLimitSituation.cone = D.limitCone := rfl

/-- **Stacks 07SF, part (1), in a descent situation.** Every projection from the limit of a
descent situation to one of its stages is affine, provided the inverse system is small for the
site, `AlgebraicGeometry.Space.IsSiteSmall`.

This is `AlgebraicGeometry.Space.LimitSituation.isAffineHom_π` read through
`AlgebraicGeometry.Space.DescentSituation.toLimitSituation`; the smallness hypothesis is
literally the same one, the inverse system being unchanged by that passage. -/
theorem isAffineHom_limitCone_π_of_isSiteSmall (hb : IsSiteSmall B S hS D.system) (i : Iᵒᵖ) :
    IsAffineHom B S hS (D.limitCone.π.app i) :=
  D.toLimitSituation.isAffineHom_π_of_isSiteSmall hb i

end DescentSituation

end AlgebraicGeometry.Space

end
