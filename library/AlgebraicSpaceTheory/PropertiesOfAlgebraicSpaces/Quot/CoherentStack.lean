/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStack.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperClosedSubset
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.Tags.StacksAttribute

/-!
# The category of coherent sheaves with proper support (Stacks 08KB)

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site.
Stacks 08KB introduces the category `Coh_{X/Y}` whose objects are the triples `(T, g, F)` with
`T` a scheme of the site over `S`, `g : T ⟶ Y` a morphism to the base and `F` a quasi-coherent
`𝒪_{X_T}`-module of finite presentation, flat over `T` and with support proper over `T`, where
`X_T = X ×_Y T`.  A morphism `(T, g, F) ⟶ (T', g', F')` is a pair `(h, φ)` of a morphism
`h : T ⟶ T'` over `Y` and an isomorphism `φ : (X_h)^*F' ⟶ F` of `𝒪_{X_T}`-modules, `X_h` being
the induced morphism of base changes.  Composition composes the base maps and the inverse
images of the module isomorphisms, and the projection `(T, g, F) ↦ (T, g)` is a functor to the
schemes over `Y`.

## Main definitions

* `AlgebraicGeometry.Space.CoherentSituation`: **Stacks 08KB**, the standing data — the
  finitely presented morphism of algebraic spaces.

## Implementation notes

**The category laws are conditional, the objects, morphisms, identities and composition are
not.**  Composition is associative and unital exactly because the inverse images of 03LU are
pseudofunctorial, and that pseudofunctoriality is not available in this development; it is
carried as the single hypothesis `AlgebraicGeometry.Space.ModulePushforwardCoherence`, the
coherence data for the *direct* images, from which the inverse-image coherences follow.  This
is the same condition, in the same shape, as the one carried by the relative Hom functor of
Stacks 08JT in `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Quot/RelativeHom.lean`.
The three pieces of data
08KB fixes — the standing data, the objects and the morphisms — are unconditional, and they are
what the tag attributes sit on.

The triple `(T, g)` is an object of `AlgebraicGeometry.Space.SchemesOver`, a costructured arrow
of the inclusion of schemes as algebraic spaces, so a morphism of such triples is a morphism of
schemes over `S` together with the commutation with the two morphisms to `Y` — exactly the
datum `h` of the source.  The base change `X_T`, its projection to `T` and the induced morphism
`X_h` of base changes are `AlgebraicGeometry.Space.baseChangeSpace`,
`AlgebraicGeometry.Space.baseChangeInclusion` and `AlgebraicGeometry.Space.baseChangeMap` of
the same file; `X_h` is the morphism *induced by the universal property*, so
`AlgebraicGeometry.Space.baseChangeMap_comp` is an honest equality of morphisms and no
cartesian-square conditions have to be carried in the morphism structure.

The module isomorphism is recorded as a morphism together with
`CategoryTheory.IsIso` rather than as a `CategoryTheory.Iso`, which is what makes
`AlgebraicGeometry.Space.CoherentHom.ext` a two-field extensionality lemma in the shape of
`CategoryTheory.Grothendieck.ext`: the type of the morphism depends on the base map, so the
comparison of two morphisms transports along an equality of base maps, and transporting a
single morphism is `CategoryTheory.eqToHom` while transporting an isomorphism is not.

The three category laws are reduced to the abstract composition calculus of
`CategoryTheory.Functor.fibreComp` below, which takes the relevant coherence of Stacks 03LU
as a hypothesis in the shape the consumer already has it.  This is not a matter of taste: the
comparisons of inverse images contain `CategoryTheory.eqToIso` factors, and the implementation
notes of
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePushforwardCoherence.lean`
record that the kernel does not finish checking a proof of a statement that projects the
underlying morphism of such a comparison.  Factoring through a general statement about an
abstract comparison leaves only a syntactic match at the point of use, as it does for the
relative Hom functor.

Closedness of the support is carried as an existential in the object, as is the
locally-finite-type hypothesis on the projection `X_T ⟶ T`, because
`AlgebraicGeometry.Space.IsProperOver` of Stacks 0CZD takes both as arguments: there is no
result in this development showing the support of a module of finite presentation to be closed.

The module universe is the universe of the structure rings, as it is for
`AlgebraicGeometry.Space.modulePullback`.

## References

* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

/-! ### Composing fibre morphisms along a comparison of inverse images

This section is general category theory and belongs in a file of its own next to
`library/Preliminaries/Categories/Functor/ConjugateHom.lean`, whose `CategoryTheory.Functor.conjHom`
plays the same role for a morphism between two values of one functor that
`CategoryTheory.Functor.fibreComp` plays for a morphism out of a value of one functor.  It is
here because nothing else consumes it yet. -/

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] pointTopology

/-! ### The standing data -/

/-- **Stacks 08KB, the standing data.**  A morphism `f : X ⟶ Y` of algebraic spaces over `S` of
finite presentation: the relative algebraic space whose coherent sheaves with proper support
the category `Coh_{X/Y}` classifies. -/
@[stacks 08KB "the relative algebraic space"]
structure CoherentSituation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) where
  /-- The source of the morphism. -/
  X : AlgebraicSpaces B S hS
  /-- The target of the morphism, the base over which the category is formed. -/
  Y : AlgebraicSpaces B S hS
  /-- The morphism itself. -/
  f : X ⟶ Y
  /-- It is of finite presentation (Stacks 03XP). -/
  finitePresentation : IsFinitePresentation B S hS f.hom

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace CoherentSituation

variable (D : CoherentSituation B S hS)

/-- The base change `X_T = X ×_Y T` of the situation to a scheme `T` over `Y`. -/
abbrev space (T : SchemesOver D.Y) : AlgebraicSpaces B S hS := baseChangeSpace D.f T

/-- The projection `X_T ⟶ T` of the base change to its test scheme. -/
abbrev projection (T : SchemesOver D.Y) :
    D.space T ⟶ (schemeSpaceFunctor B S hS).obj T.left :=
  baseChangeInclusion D.f T

/-- The morphism `X_h : X_T ⟶ X_{T'}` of base changes induced by a morphism `h : T ⟶ T'` of
schemes over `Y`. -/
abbrev relativeMap {T T' : SchemesOver D.Y} (h : T ⟶ T') : D.space T ⟶ D.space T' :=
  baseChangeMap D.f h

end CoherentSituation

end AlgebraicGeometry.Space

end
