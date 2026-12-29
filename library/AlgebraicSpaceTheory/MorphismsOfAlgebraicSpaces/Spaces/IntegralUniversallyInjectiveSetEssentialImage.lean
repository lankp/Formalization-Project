/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralUniversallyInjectiveSetEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import SchemeTheory.GroupoidSchemes.InvariantPointsHelpers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import SchemeTheory.EtaleCohomology.Descent.PropertyC
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartCoverDensity
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionChartLocalFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtalePushforwardFullyFaithful
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# The essential image of the small étale direct image of sheaves of sets along an integral
universally injective morphism

Let `f : Y ⟶ X` be an integral and universally injective morphism of algebraic spaces over a
scheme `S`. This file proves that a sheaf of sets on the small étale site of `X` lies in the
essential image of the direct image along `f` exactly when its restriction to the open
complement of the image of the point set of `Y` is the singleton sheaf. That is the
essential-image clause of Stacks 0AEH, part (1); the abelian clause is in
`StacksFrontier/AlgebraicGeometry/Spaces/IntegralUniversallyInjectiveEssentialImage.lean` and the
full-faithfulness and left-inverse clauses in
`StacksFrontier/AlgebraicGeometry/Spaces/IntegralUniversallyInjectiveSmallEtale.lean`.

## Main definitions

* `AlgebraicGeometry.Space.smallToposMorphismPushforwardRepresentable`: Stacks 03G8 at the
  universe `u + 1` of the small étale site — for a representable morphism the direct image of
  the morphism of small étale topoi of Stacks 03G2, part (3) is restriction along base change of
  étale scheme charts.

## Implementation notes

The clause is proved at `Type (u + 1)`, the coefficient universe of the morphism of small étale
topoi of Stacks 03G2, part (3), which is the `f_{small, *}` of the source; that is also where
the identification of the stalk of an inverse image with the stalk at the image point, part (4)
of Stacks 04K2, is available for sheaves of sets
(`AlgebraicGeometry.Space.smallEtaleInverseImageStalkIso`). The same clause at `Type u` would
need that identification one universe down, which the implementation notes of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionDirectImageOffSubspace`
explain is not a
re-instantiation but a restatement.

Neither half of the clause is proved by reduction to charts. The "only if" half is sectionwise:
by Stacks 03LP the restriction along the open immersion of the complement is computed by
composing charts, and by Stacks 03G8 the direct image is restriction along chart base change, so
a section over a chart of the complement is a section over a chart of `Y` whose underlying
scheme is empty, of which there is exactly one. The "if" half is stalkwise, and uses the
geometric-point lift of
`AlgebraicGeometry.Space.exists_geometricPoint_map_eq_of_mem_range_of_isIntegralHom` on
`f(|Y|)` and the one for an open immersion on the complement — every geometric point of `X` lies
on one or the other, because the two point sets are complementary.

Universal injectivity is used only through full faithfulness, as in the source; the direct image
is the singleton sheaf off `f(|Y|)` for every integral morphism, as is the complement's being an
open subspace.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 04FX](https://stacks.math.columbia.edu/tag/04FX)
* [Stacks Project, Tag 04FZ](https://stacks.math.columbia.edu/tag/04FZ)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
* [Stacks Project, Tag 0AEH](https://stacks.math.columbia.edu/tag/0AEH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Y X : AlgebraicSpaces B S hS}

/-- **Stacks 03G8 at the universe of the small étale site.** For a representable morphism of
algebraic spaces the direct image of sheaves of sets of the morphism of small étale topoi of
Stacks 03G2, part (3) is restriction along base change of étale scheme charts.

This is `AlgebraicGeometry.Space.smallEtaleRingedToposHom_representable` one universe up: the
two comparisons of the small and spaces-étale direct images, Stacks 03G2, part (3) and part (4),
agree after whiskering with the comparison equivalence of Stacks 03G1, and that equivalence
reflects the identification. -/
def smallToposMorphismPushforwardRepresentable (f : Y ⟶ X)
    (hr : yoneda.relativelyRepresentable f.hom) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hr).toIsContinuous
    (smallToposMorphism B S hS f).pushforward ≅
      (smallBaseChange B S hS f hr).sheafPushforwardContinuous (Type (u + 1))
        (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
  letI := (smallBaseChange_isMorphismOfSites B S hS f hr).toIsContinuous
  ((Functor.whiskeringLeft _ _ _).obj
    ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type (u + 1))
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y))).preimageIso
    (smallToposMorphism_comparison B S hS f ≪≫
      (smallBaseChangePushforwardComparison B S hS f hr (Type (u + 1))).symm)

end AlgebraicGeometry.Space

end
