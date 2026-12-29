/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleEquivalenceRelationQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafChartFromDiagonal
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import Preliminaries.SetTheory.OpenCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaDesc

/-!
# The quotient of a scheme by an étale equivalence relation

Let `S` be a scheme, let `U` and `R` be objects of the big fppf site of `S`, and let
`s, t : R ⟶ U` be a pair of morphisms whose associated pre-relation on `U ×_S U` is an étale
equivalence relation. Stacks 02WW asserts that the quotient sheaf `U/R` is an algebraic space
over `S` and that `(U, R, U ⟶ U/R)` is a presentation of it. This file proves that, for an
arbitrary `U` — the affine case being Stacks 0265 — conditional on one effective-descent
hypothesis. That hypothesis is itself a theorem of this development, so the results below are
discharged outright in
`AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentationUnconditional`, which is where
`@[stacks 02WW]` sits.

The algebraic-space property itself is
`AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_relation_of_diagDescent`, proved by
glueing the affine pieces; this file draws the remaining three conclusions of the source from
it.

## Main results

* `AlgebraicGeometry.Space.quotientMap_surjective_of_coveringSieveDescent`,
  `AlgebraicGeometry.Space.quotientMap_etale_of_coveringSieveDescent` and
  `AlgebraicGeometry.Space.quotientMap_isPullback_of_coveringSieveDescent`: the canonical map
  `U ⟶ U/R` is surjective and étale after every representable base change, and the relation
  is its kernel pair.

## Implementation notes

**The surviving hypothesis, and why nothing here is tagged.** Every result in this file
carries

```
IsEffectiveDescentAlongCoveringSieve B S hS
  (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)
```

effective descent of monomorphisms locally of finite type along the covering sieves of the big
fppf site of `S`. It enters only through
`AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_relation_of_diagDescent`, which is where
the three conclusions of Stacks 0265 are glued over the affine opens of `U`.

The hypothesis is *not* the standing open assumption of
`AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent`, which is taken at the property
of
Stacks 02W8 and is strictly different: the predicate mentions its property both in its
hypothesis and in its conclusion, so it is monotone in neither direction and neither instance
implies the other. The smaller property used here lies below the monomorphisms, where
`AlgebraicGeometry.Scheme.size_le_of_mono` pays for the affine-to-arbitrary passage, and so it
is **proved outright** by
`AlgebraicGeometry.Space.isEffectiveDescentAlongCoveringSieve_monomorphisms_inf_lft`. Nothing
here carries `@[stacks 02WW]` all the same, because these statements are the conditional ones;
the tag sits on the discharged forms in
`AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentationUnconditional`.

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable [HasSheafify (BigFppfOver.topology B S hS) (Type u)]
variable {R U : BigFppfOver B S hS} (s t : R ⟶ U)

/-- **Stacks 02WW, surjectivity of the quotient map**, conditional on effective descent along
the covering sieves of the big fppf site of `S` at the monomorphisms locally of finite type and
on nothing else. It does **not** carry `@[stacks 02WW]`: the discharged form is
`AlgebraicGeometry.Space.quotientMap_surjective`. -/
theorem quotientMap_surjective_of_coveringSieveDescent
    [IsEtaleEquivalenceRelation (relation B S hS s t)]
    (hdesc : IsEffectiveDescentAlongCoveringSieve B S hS
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientMap B S hS s t) :=
  quotientMap_surjective_of_relativelyRepresentable B S hS s t
    (relativelyRepresentable_quotientMap_of_isAlgebraicSpace B S hS s t
      (isAlgebraicSpace_quotientSheaf_relation_of_diagDescent B S hS s t hdesc))

/-- **Stacks 02WW, étaleness of the quotient map**, conditional on effective descent along the
covering sieves of the big fppf site of `S` at the monomorphisms locally of finite type and on
nothing else. It does **not** carry `@[stacks 02WW]`: the discharged form is
`AlgebraicGeometry.Space.quotientMap_etale`. -/
theorem quotientMap_etale_of_coveringSieveDescent
    [IsEtaleEquivalenceRelation (relation B S hS s t)]
    (hdesc : IsEffectiveDescentAlongCoveringSieve B S hS
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientMap B S hS s t) :=
  quotientMap_etale_of_relativelyRepresentable B S hS s t
    (relativelyRepresentable_quotientMap_of_isAlgebraicSpace B S hS s t
      (isAlgebraicSpace_quotientSheaf_relation_of_diagDescent B S hS s t hdesc))

end AlgebraicGeometry.Space

end
