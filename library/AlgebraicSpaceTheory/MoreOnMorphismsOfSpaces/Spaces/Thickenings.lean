/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Preliminaries.Tags.StacksAttribute

/-!
# Thickenings of algebraic spaces (Stacks 05ZK)

An algebraic space `X'` over a scheme `S` is a *thickening* of a closed subspace `X ⊂ X'`
when the two have the same associated topological space. Here a closed subspace is a
subfunctor `G` of the presheaf underlying `X'` which is itself an algebraic space and whose
inclusion is a closed immersion (`AlgebraicGeometry.Space.IsClosedSubspace`), and "the same
topological space" is recorded as surjectivity of the induced map on points
`AlgebraicGeometry.Space.pointsMap`: a closed immersion is already injective on points, so
surjectivity is exactly the assertion that no point is added.

Parts (2), (3) and (4) of the source definition — first-order, finite-order and `n`th-order
thickenings — measure the order of a thickening by powers of the sheaf of ideals defining
the closed subspace. They are defined in
`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/Order.lean`, through the chartwise
defining ideal `definingIdealAt`; see the implementation notes.

Parts (5) and (6) are defined here. A morphism of thickenings `(X ⊂ X') → (Y ⊂ Y')` is a
morphism `f' : X' ⟶ Y'` carrying `X` into `Y`; the restriction `f = f'|_X : X ⟶ Y` is then
the factorisation of `f'|_X` through the closed subspace `Y`. Over a base algebraic space
all four spaces carry a structure morphism, and `X ⟶ X'`, `Y ⟶ Y'` and `f'` are required to
commute with them.

## Main definitions

* `AlgebraicGeometry.Space.IsThickening`: **Stacks 05ZK**, part (1).

## Implementation notes

The name `IsThickening` is already taken twice at the level of **schemes** — Stacks 04EX,
`DCAG.Thickenings.IsThickening` in `library/SchemeTheory/MoreOnMorphisms/Thickenings.lean` and in
`library/SchemeTheory/MoreOnMorphisms/Thickenings.lean` — and once for
**ringed spaces**, as `AlgebraicGeometry.RingedSpaceThickening.IsThickening`. The notion
here is none of those: it is a predicate on a subfunctor of an algebraic space over a base
scheme. It therefore lives in the namespace `AlgebraicGeometry.Space`, alongside the other
subspace predicates `AlgebraicGeometry.Space.IsClosedSubspace` and
`AlgebraicGeometry.Space.IsOpenSubspace` that it is built from. Inside a context that opens
`AlgebraicGeometry`, the scheme-level notion must be written with its full prefix, exactly
as for `AlgebraicGeometry.IsClosedImmersion` versus
`AlgebraicGeometry.Space.IsClosedImmersion`.

Parts (2) to (4) of Stacks 05ZK are stated through the canonical defining ideal sheaf of a
closed subspace, which is Stacks 03MB. In this library neither 03MB nor the morphism of
small étale ringed topoi of Stacks 03G8 that 03MB is phrased through exists, so there is no
quasi-coherent ideal sheaf to take powers of, so a definition of the `n`th-order condition
phrased through Stacks 03MB would have to project data out of an object this library does
not construct. The order conditions do not need it: `definingIdealAt`, the defining ideal
read off an étale scheme chart, is enough to say that a power of the ideal vanishes, and
`AlgebraicGeometry.Space.IsNthOrderThickening` and its first- and finite-order variants are
defined that way in `Thickenings/Order.lean`, which also proves that the order descends to
every chart. Part (1) remains self-contained here, and is the only part used topologically.

Parts (5) and (6) are stated with the closed subspaces kept as subfunctors, matching part
(1): "`f'(X) ⊂ Y`" becomes `G.image f'.hom ≤ H` for the subfunctor image of
`CategoryTheory.Subfunctor.image`, and `f = f'|_X` is the factorisation
`CategoryTheory.Subfunctor.lift` of `G.ι ≫ f'.hom` through `H`. A thickening is in
particular a closed subspace, hence an algebraic space, so its subfunctor is an object of
`AlgebraicGeometry.AlgebraicSpaces` through
`AlgebraicGeometry.Space.IsThickening.subspace`, and `f` is a morphism of algebraic spaces
over `S`; that is `AlgebraicGeometry.Space.IsMorphismOfThickenings.restrictSpace`. In part
(6) the structure morphisms of the two subspaces are carried as separate data, as the source
does, and the requirement that `X ⟶ X'` and `Y ⟶ Y'` be morphisms over the base is the
equation identifying them with the composites.

## References

* [Stacks Project, Tag 05ZK](https://stacks.math.columbia.edu/tag/05ZK)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

/-- **Stacks 05ZK, part (1).** A closed subspace `G` of an algebraic space `X` over `S` is a
*thickening* of `X` when the two have the same associated topological space, i.e. when the
map on points induced by the closed immersion `G.ι` is surjective. -/
@[stacks 05ZK "part (1): thickening"]
abbrev IsThickening (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (G : Subfunctor X.1) : Prop :=
  IsClosedSubspace B S hS G ∧
    Function.Surjective (pointsMap B S hS G.toFunctor G.ι)

add_to_stacks 05ZK "parts (5) and (6): morphisms of thickenings, also over a base"
  CategoryTheory.Arrow.Hom

end AlgebraicGeometry.Space

end
