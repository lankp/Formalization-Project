/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Modifications.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Preliminaries.Tags.StacksAttribute

/-!
# Modifications of an algebraic space and their base change

Let `W` be an algebraic space over a scheme `S` and let `W₀` be a subfunctor of `W`,
thought of as an open subspace. A *modification of `W` outside `W₀`* is an algebraic space
over `W` whose base change to `W₀` is an isomorphism, that is, a morphism of algebraic
spaces `X ⟶ W` which is an isomorphism over `W₀`. These form a full subcategory of the
slice category over the presheaf underlying `W`.

Base change along a morphism `f : V ⟶ W` of algebraic spaces carries a modification of `W`
outside `W₀` to a modification of `V` outside the preimage `f^{-1}W₀`, and the resulting
functor is the restriction of the pullback functor `Over W ⥤ Over V`.

Requiring in addition that the structure morphism be locally of finite type cuts out the
modifications used in the algebraization of formal modifications: the category whose objects
are the morphisms `X ⟶ W` of algebraic spaces which are locally of finite type and become
isomorphisms over `W₀`.

## Main definitions

* `AlgebraicGeometry.Space.openComplement` is the open complement of a subfunctor: a
  section lies in it when every restriction of that section which factors through the
  subfunctor is over an empty scheme.
* `AlgebraicGeometry.Space.IsModification` and `AlgebraicGeometry.Space.Modification` are
  the property and the category of algebraic spaces over `W` which are unchanged over `W₀`.

## Implementation notes

The complement of a subfunctor is defined by the condition that every base change which
factors through the subfunctor has empty source scheme, which is the sheaf-theoretic way of
saying that a section misses the subfunctor.

Being a modification is phrased with `CategoryTheory.Limits.pullback.snd` of the structure
morphism along the inclusion of the subfunctor, so the condition is literally that the base
change to `W₀` is an isomorphism. The base-change functor is obtained by lifting
`CategoryTheory.Over.pullback` through the full subcategory, so the natural isomorphism
asked for by the statement is the identity.

The geometric input is `AlgebraicGeometry.isAlgebraicSpace_pullback` for the fibre product
of algebraic spaces and `CategoryTheory.Subfunctor.isPullback_fromPreimage` for the fact
that the preimage of a subfunctor is a fibre product; everything else is pasting of fibre
product squares.

The finite-type condition is imposed on top of `IsModification` rather than alongside its two
conjuncts, so that the two notions share one definition and every lemma about modifications
applies to the finite-type ones through `IsFiniteTypeModification.isModification`. Both are
stated for an arbitrary subfunctor `W₀`, since openness of `W₀` is not needed to form the
category; in the application `W` is the spectrum of a Noetherian ring and `W₀` the complement
of the closed set cut out by an ideal, which is `openComplement`.

## References

* [Stacks Project, Tag 0BGY](https://stacks.math.columbia.edu/tag/0BGY)
* [Stacks Project, Tag 0AS2](https://stacks.math.columbia.edu/tag/0AS2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The open complement of a closed subspace: a section lies in it if every
restriction of that section which factors through the closed subspace is over
an empty scheme. -/
def openComplement {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T : Subfunctor W) : Subfunctor W where
  obj U := {x | ∀ (A : (BigFppfOver B S hS)ᵒᵖ) (a : U ⟶ A),
    W.map a x ∈ T.obj A → IsEmpty ((BigFppfOver.toScheme B S hS).obj A.unop)}
  map := by
    intro U V i x hx A a ha
    apply hx A (i ≫ a)
    simpa only [Functor.map_comp_apply] using ha

end AlgebraicGeometry.Space

end
