/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposSmallModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.ModulesOnSites.RingedToposHom

/-!
# The equi-universe small model of a ringed topos

A ringed topos in the sense of Stacks 01D3 is an `AlgebraicGeometry.RingedTopos.{v, u, w}`: a
site with objects in `Type u` and morphisms in `Type v`, carrying a sheaf of commutative rings
with sections in `Type w`.  Much of the ringed-topos machinery — Stacks 06YY, 05VD, 07A4, and
the localization of Stacks 04IF — is stated for a `RingedTopos.{w, w, w}`, where the three
universes agree, and is therefore unavailable for the sites of algebraic geometry, whose objects
lie one universe above their morphisms and their sections.

Whenever the underlying site is *essentially small* at the universe `w` of the sections, that
gap closes: the site has a model whose objects and morphisms both lie in `Type w`, and
transporting the topology and the structure sheaf along the comparison with that model produces
a `RingedTopos.{w, w, w}` together with a comparison which is an *equivalence* of ringed topoi,
its structure map being the unit isomorphism of Mathlib's equivalence of sheaf categories.

This file builds that model once, at free universes.

## Main definitions

* `AlgebraicGeometry.RingedTopos.smallModelTopology`: the topology transported to a small model
  of the site, namely the topology induced by the comparison.
* `AlgebraicGeometry.RingedTopos.smallModelStructureSheaf`: the structure sheaf transported to
  the model, the restriction of the given one along the comparison.

## Implementation notes

**The model is presented by the topology and the structure sheaf, not by the packed ringed
topos.**  `AlgebraicGeometry.RingedTopos.smallModel` takes a topology and a sheaf of commutative
rings on it rather than a `RingedTopos`, so that at a concrete site every instance is demanded at
the site's own spelling of its topology.  Taking a `RingedTopos` would force the instances to be
demanded at the projection `X.J`, which does not reduce at instance transparency, and every
`HasSheafify`, `WEqualsLocallyBijective` and `HasSheafCompose` instance of the model would have
to be restated there.  The two comparison morphisms are the exception: a morphism of ringed topoi
needs a `RingedTopos` on each side, so they take the packed ringed topos, and their continuity
fields are supplied as explicit `inferInstanceAs` at the unprojected spelling.

**The structure map of the comparison is the unit of Mathlib's equivalence of sheaf
categories.**  `CategoryTheory.Equivalence.sheafCongr` for the comparison and the induced
topology has restriction along the inverse of the comparison as its functor and restriction along
the comparison as its inverse, and both coincide *on the nose* with the
`CategoryTheory.Functor.sheafPushforwardContinuous` spellings that
`AlgebraicGeometry.RingedToposSiteHom` is stated with.  So the unit isomorphism of that
equivalence, evaluated at the structure sheaf, already has the type of the structure map; no
bridge is needed and invertibility is `CategoryTheory.Iso.isIso_hom`.

**Why the limits of the structured-arrow categories are declared here.**  The restriction
functors along the two comparisons are equivalences only once the comma categories indexing the
right Kan extensions have the relevant limits, and Mathlib asks for those as instances.  They
hold because the comma categories are essentially small at `w`: the model is small and the site
is locally small at `w`, both consequences of essential smallness.  Stated at an arbitrary
complete category they serve for sheaves of sets, of abelian groups and of commutative rings
alike.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

namespace AlgebraicGeometry.RingedTopos

section Site

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]

/-- The comma categories indexing the right Kan extension along the comparison of a site with a
small model of it have all limits of a complete category whose morphisms lie in the universe of
the model: they are essentially small there, the model being small and the site locally small. -/
instance hasLimitsOfShape_structuredArrow_equivSmallModel_inverse_op (W : Cᵒᵖ)
    (A : Type u') [Category.{w} A] [HasLimits A] :
    HasLimitsOfShape (StructuredArrow W (equivSmallModel.{w} C).inverse.op) A :=
  have : EssentiallySmall.{w}
      (StructuredArrow W (equivSmallModel.{w} C).inverse.op) := inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The same for the comparison in the other direction.  Together with the previous instance this
is what makes the two restriction functors between the sheaves of a site and the sheaves of its
small model equivalences. -/
instance hasLimitsOfShape_structuredArrow_equivSmallModel_functor_op
    (W : (SmallModel.{w} C)ᵒᵖ) (A : Type u') [Category.{w} A] [HasLimits A] :
    HasLimitsOfShape (StructuredArrow W (equivSmallModel.{w} C).functor.op) A :=
  have : EssentiallySmall.{w}
      (StructuredArrow W (equivSmallModel.{w} C).functor.op) := inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The topology of a site transported to a small model of it: the topology induced on the model
by the comparison, which is the finest one making the comparison continuous and for which the
comparison is a dense subsite inclusion in both directions. -/
noncomputable abbrev smallModelTopology (J : GrothendieckTopology C) :
    GrothendieckTopology (SmallModel.{w} C) :=
  (equivSmallModel.{w} C).inverse.inducedTopology J

end Site

section Model

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]
  (J : GrothendieckTopology C) (O : Sheaf J CommRingCat.{w})

/-- The structure sheaf of the model: the restriction, along the comparison of the site with its
small model, of a sheaf of commutative rings on the site.

This is named, rather than written out inside `AlgebraicGeometry.RingedTopos.smallModel`, so
that statements about sheaves of modules on the model can be made without going through the
structure projection `(smallModel J O).O`: that projection does not unfold at instance
transparency, and a statement phrased with it forces every `HasSheafify`,
`WEqualsLocallyBijective` and `HasSheafCompose` instance to be restated at the projected
spelling of the topology. -/
noncomputable abbrev smallModelStructureSheaf :
    Sheaf (smallModelTopology.{w} J) CommRingCat.{w} :=
  ((equivSmallModel.{w} C).inverse.sheafPushforwardContinuous CommRingCat.{w}
    (smallModelTopology.{w} J) J).obj O

end Model

end AlgebraicGeometry.RingedTopos

end
