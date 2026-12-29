/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SiteLocalSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf

/-!
# Locally surjective maps of presheaves on the big fppf site

Three local-surjectivity facts which the study of quotient sheaves on a big fppf site uses
repeatedly: that the sheafification unit is locally surjective with no relation between the
universe of the values and the universes of the site, that the projection of a scheme onto
the quotient sheaf of a pre-relation on it is locally surjective, and that a flat, surjective
morphism of objects of the big fppf site of `S` which is locally of finite presentation
induces a locally surjective map on functors of points.

## Main results

* `DCAG.Groupoids.toQuotientSheaf_isLocallySurjective`: the canonical projection onto the
  quotient sheaf of a pre-relation is locally surjective.

## Implementation notes

Mathlib's `CategoryTheory.Presheaf.isLocallySurjective_toSheafify` asks the values of the
presheaf to lie in `Type (max u v)` for `C : Type u` with `Category.{v} C`; the big fppf site
of `S` lives in `Type (u + 1)` with morphisms in `Type u` and its sheaves of interest take
values in `Type u`, so that instance does not apply.  The statement here has three
independent universes and is proved instead from the universal property: the range subfunctor
of the sheafification unit sheafifies to a split epimorphism onto the sheafification, and a
monomorphism which is a split epimorphism is an isomorphism, which is local surjectivity.

Local surjectivity of the projection onto the quotient sheaf is local surjectivity of the
projection onto the quotient *presheaf*, which is objectwise surjective because a coequalizer
of types is, composed with the sheafification unit.

The last statement is Stacks 05VM applied to the representable morphism of sheaves induced by
a morphism of the site, together with full faithfulness of the inclusion of the site into
`S`-schemes, which makes the comparison between the two spellings of the functor of points an
isomorphism.

## References

* [Stacks Project, Tag 05VM](https://stacks.math.columbia.edu/tag/05VM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.Groupoids

/-- The canonical projection from the functor of points of `U` onto the quotient sheaf of a
pre-relation on `U` is locally surjective. -/
theorem toQuotientSheaf_isLocallySurjective {S : AlgebraicGeometry.Scheme.{u}} {C : Type v}
    [Category.{w} C] (J : GrothendieckTopology C) [HasSheafify J (Type u)] (F : C ⥤ Over S)
    {R U : Over S} (j : PreRelation R U) :
    Presheaf.IsLocallySurjective J (toQuotientSheaf J F j) :=
  isLocallySurjective_toQuotientSheaf J F j

end DCAG.Groupoids

end
