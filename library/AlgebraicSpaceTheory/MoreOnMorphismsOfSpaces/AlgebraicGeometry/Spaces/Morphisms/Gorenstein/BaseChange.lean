/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Descent.Germs.GorensteinFiber
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurvesPlusStrictlyFull
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Defs

/-!
# Gorenstein morphisms of algebraic spaces and base change

Let a morphism of algebraic spaces over `S` have locally Noetherian fibres, and base change it
along a morphism locally of finite type. Gorensteinness at a point is preserved, and it is
reflected when either the original morphism is flat at the image point or the base morphism is
flat at the corresponding point.

## Implementation notes

The three declarations state parts (1), (2) and (3) of the source lemma. The base change is the
presheaf fibre product with its second projection, so the images of the point of the
base-changed source in the original source and in the new target are its images under the two
projections on points.

The proof is the étale-local reduction the source gives. Compatible charts are chosen in the
order the source chooses them: a surjective étale scheme chart `V` of the target, a surjective
étale chart `V'` of the fibre product of the new target with `V`, and a surjective étale chart
`U` of the fibre product of the source with `V`. The fibre product `U ×_V V'` in the site is
then a chart of the base change: its étale surjective morphism to the base change is the base
change of the chart `U` along `V' ⟶ V` followed by the base change of the chart `V'` along the
base change itself, both of which are exhibited as pullback squares of presheaves.

Both conjuncts of `AlgebraicGeometry.Space.IsGorensteinAt` are chart conditions of Tag 04NC, so
they are evaluated on those charts by
`AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_iff_of_chart`, and the statements become
the scheme statements of Tag 0C07 for the chart morphisms `U ⟶ V` and `V' ⟶ V`. The source of
the scheme-level base change is Mathlib's chosen fibre product rather than the chart `U ×_V V'`,
and the two are compared by the canonical isomorphism of
`CategoryTheory.Limits.PreservesPullback.iso` together with the module's own étale-square
transfer lemma, which transfers the scheme-level predicate across a commuting square with étale
verticals; that transfer is again the étale locality of the two germ properties, so nothing
beyond Tag 04NB is used.

The standing hypotheses are what make the scheme-level statement applicable: local
Noetherianity of the fibres of the morphism of spaces gives local Noetherianity of the fibres of
the chart morphism `U ⟶ V` through Tag 0CUW, and `Y' ⟶ Y` being locally of finite type gives the
same for the chart morphism `V' ⟶ V` directly from the chart definition of Tag 03XF.

## References

* [Stacks Project, Tag 0E18](https://stacks.math.columbia.edu/tag/0E18)
* [Stacks Project, Tag 0C07](https://stacks.math.columbia.edu/tag/0C07)
* [Stacks Project, Tag 0E14](https://stacks.math.columbia.edu/tag/0E14)
* [Stacks Project, Tag 0E13](https://stacks.math.columbia.edu/tag/0E13)
* [Stacks Project, Tag 04NB](https://stacks.math.columbia.edu/tag/04NB)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 0CUX](https://stacks.math.columbia.edu/tag/0CUX)
* [Stacks Project, Tag 0CUW](https://stacks.math.columbia.edu/tag/0CUW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Scheme-level transfer along an étale square -/

/-- Gorensteinness of a morphism of schemes with locally Noetherian fibres at a point of its
source is flatness there together with the fibre local ring condition on the induced morphism of
germs. -/
theorem schemeIsGorensteinAt_iff_germ {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x : X) :
    Scheme.Hom.IsGorensteinAt f hf x ↔
      IsFlatAt f.toLRSHom.toShHom x ∧
        HasGorensteinFiberLocalRing (MorphismOfGerms.ofSchemeHom f x) := by
  have : IsLocallyNoetherian (f.fiber (f x)) := hf (f x)
  rw [hasGorensteinFiberLocalRing_ofSchemeHom_iff_of_isNoetherianRing]

/-! ### Shared chart machinery -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Gorensteinness of a morphism of algebraic spaces at a point of its source, read off a
pointed étale chart whose chart morphism has locally Noetherian fibres. -/
theorem isGorensteinAt_iff_chart
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (x : points B S hS X)
    (c : EtaleChartAtPoint B S hS f x)
    (hc : ∀ y, IsLocallyNoetherian
      (((BigFppfOver.toScheme B S hS).map c.h).fiber y)) :
    IsGorensteinAt B S hS f x ↔
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map c.h) hc
        (c.sourcePoint B S hS) := by
  have hflat := holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
    (@MorphismOfGerms.IsFlat.{u}) MorphismOfGerms.isEtaleLocalOnSourceAndTarget_isFlat f x c
  have hfib := holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
    (@HasGorensteinFiberLocalRing.{u})
    hasGorensteinFiberLocalRing_isEtaleLocalOnSourceAndTarget f x c
  rw [schemeIsGorensteinAt_iff_germ]
  refine Iff.and (hflat.trans ?_) hfib
  exact MorphismOfGerms.isFlat_ofSchemeHom_iff _ _

attribute [local instance] etale_isStableUnderComposition surjective_isStableUnderComposition

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_GorensteinBaseChange :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_GorensteinBaseChange
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_GorensteinBaseChange B S hS).has_limit _

end Space

end AlgebraicGeometry

end
