/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.EssentiallySmallSite
public import Preliminaries.Tags.StacksAttribute

/-!
# The relative morphism functor (Stacks 05Y2)

Let `S` be a scheme contained in a big fppf site `B` and let `z : Z ⟶ Q` and `x : X ⟶ Q` be
morphisms of presheaves on the big fppf site of `S` — in the source, morphisms of algebraic spaces
over `S`. Stacks 05Y1 considers, for a test object `T`, the pairs `(a, b)` consisting of a morphism
`a : T ⟶ Q` and a morphism `b : T ×_{a, Q} Z ⟶ X` over `Q`, and Stacks 05Y2 assembles them into a
functor

```text
Mor_Q(Z, X) : (Sch/S)ᵒᵖ ⥤ Set,    T ↦ {(a, b) as above}.
```

This file constructs that functor together with its projection to `Q` and the identification of its
sections with pairs. The pair type is `AlgebraicGeometry.Space.RelativeMorphism`, in the source's
second description of `b` — a morphism to `X` rather than to `T ×_{a, Q} X`. The diagram the source
displays is `AlgebraicGeometry.Space.RelativeMorphismDiagram`, its first description, and the two
are the same data: `AlgebraicGeometry.Space.relativeMorphismEquivDiagram` proves the equivalence
the source only notes.

The one piece of content beyond bookkeeping is that the functor must be **small-valued**, while a
pair `(a, b)` is a pair of morphisms of presheaves and so a priori one universe too large.
Smallness is not special to algebraic spaces: the big fppf site of `S` is essentially small
(`AlgebraicGeometry.Stack.essentiallySmall_bigFppfOver`), so a natural transformation of presheaves
of `u`-types on it is determined by its components on a small model, and **every** hom type of that
presheaf category is `u`-small. That is
`AlgebraicGeometry.locallySmall_presheaf_bigFppfOver`.

## Main results

* `AlgebraicGeometry.locallySmall_presheaf_bigFppfOver` and
  `AlgebraicGeometry.small_hom_presheaf`: the presheaf category of the big fppf site of `S` is
  locally `u`-small.
* `CategoryTheory.Limits.pullback.mapFst`, `CategoryTheory.Limits.pullback.mapSnd` and their
  `isPullback` lemmas: precomposing one factor of a fibre product with a morphism produces a base
  change of that fibre product.

## Implementation notes

The second component of a pair lives in `pullback p.base z`, which depends on the first component,
so the functoriality of restriction cannot be checked componentwise; it needs a transport. The
transport is isolated in `AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq`, which compares
the second components through `CategoryTheory.Limits.pullback.congrHom`. That comparison is
*literally the same `CategoryTheory.Limits.pullback.map`* as the one restriction along an identity
produces, so `AlgebraicGeometry.Space.RelativeMorphism.restrict_id` is `rfl` in its second
argument, and `restrict_comp` is one `CategoryTheory.Limits.pullback.hom_ext`.

Restriction is defined along an arbitrary morphism of test *presheaves*, not only along
`yoneda.map` of a morphism of the site; the identity and composition laws are then the plain ones,
and the presheaf is obtained by restricting along `yoneda.map`.

## References

* [Stacks Project, Tag 05Y1](https://stacks.math.columbia.edu/tag/05Y1)
* [Stacks Project, Tag 05Y2](https://stacks.math.columbia.edu/tag/05Y2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v₁ u₁

namespace AlgebraicGeometry

/-- **The presheaf category of the big fppf site of `S` is locally `u`-small.** The site is
essentially small (Stacks 000J, through
`AlgebraicGeometry.Stack.essentiallySmall_bigFppfOver`), so restriction along a small model is a
faithful functor from the presheaf category to a locally small one.

This is what makes the relative morphism functor of Stacks 05Y2 small-valued, and it needs no
hypothesis on the presheaves involved: in particular the source's proof that a morphism out of an
algebraic space is determined by its restriction to an étale atlas is not needed for smallness. -/
theorem locallySmall_presheaf_bigFppfOver (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : LocallySmall.{u} ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  have := Stack.essentiallySmall_bigFppfOver B S hS
  locallySmall_of_faithful
    ((Functor.whiskeringLeft _ _ (Type u)).obj
      (equivSmallModel.{u} (BigFppfOver B S hS)).inverse.op)

end AlgebraicGeometry

end
