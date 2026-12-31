/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/Quasicoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange

/-!
# Sheafification on localizations of the big fppf site

The big fppf site over a scheme of the site is essentially small. Hence abelian presheaves on it,
and on its localizations, have an exact sheafification.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves on the big fppf site over `S` have an exact sheafification. -/
instance hasSheafify_topology : HasSheafify (topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- Abelian presheaves on a localization of the big fppf site over `S` have an exact
sheafification. -/
instance hasSheafify_over_topology (X : BigFppfOver B S hS) :
    HasSheafify ((topology B S hS).over X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- Abelian presheaves on a localization of a localization of the big fppf site over `S` have an
exact sheafification. -/
instance hasSheafify_over_over_topology (X : BigFppfOver B S hS)
    (Y : Over X) : HasSheafify (((topology B S hS).over X).over Y) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The weak equivalences of abelian presheaves on a localization of a localization of the big
fppf site over `S` are the locally bijective morphisms. -/
instance wEqualsLocallyBijective_over_over_topology (X : BigFppfOver B S hS) (Y : Over X) :
    (((topology B S hS).over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The big fppf category over `S` has binary products. -/
instance hasBinaryProducts : HasBinaryProducts (BigFppfOver B S hS) :=
  Over.ConstructProducts.over_binaryProduct_of_pullback

end BigFppfOver

end AlgebraicGeometry

end
