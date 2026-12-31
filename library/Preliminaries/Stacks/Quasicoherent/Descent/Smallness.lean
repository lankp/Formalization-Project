/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/Descent/Smallness.lean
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
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.Descent.BaseSites
public import Preliminaries.SetTheory.Basic
public import Preliminaries.SetTheory.EssentiallySmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import Preliminaries.Tags.StacksAttribute

/-!
# A category of schemes below a size cutoff is essentially small

An affine scheme whose ring of global sections has at most `κ` elements is `Spec` of a quotient
of the polynomial ring on `κ` variables over `ℤ`, so these schemes form an essentially small
property of objects. As the underlying category of a big fppf site is essentially small,
sheafification into abelian groups exists on the big fppf sites over `S` and on the sites
associated with an essentially small category fibred in groupoids over them, and weak
equivalences of abelian presheaves there are the locally bijective maps.

## Main results

* `AlgebraicGeometry.BigFppfOver.hasWeakSheafify`,
  `AlgebraicGeometry.BigFppfOver.wEqualsLocallyBijective` and their localizations at an object:
  the sheafification instances for abelian groups on the big fppf site over `S`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 000I](https://stacks.math.columbia.edu/tag/000I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v w

namespace AlgebraicGeometry

attribute [instance] BigFppfSite.essentiallySmall_schemes

/-- Sheafification into abelian groups exists on every site with an essentially small
underlying category. -/
private theorem hasWeakSheafify_of_essentiallySmall {C : Type v} [Category.{w} C]
    [EssentiallySmall.{u} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{u} := by
  let _ : HasSheafify J AddCommGrpCat.{u} := hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  infer_instance

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Sheafification into abelian groups exists on each of the five big sites over `S`. -/
public theorem hasWeakSheafify (τ : SiteKind) :
    HasWeakSheafify (baseOverTopology B S hS τ) AddCommGrpCat.{u} :=
  hasWeakSheafify_of_essentiallySmall _

/-- Weak equivalences of abelian presheaves on each of the five big sites over `S` are the
locally bijective maps. -/
public theorem wEqualsLocallyBijective (τ : SiteKind) :
    (baseOverTopology B S hS τ).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

end BigFppfOver

end AlgebraicGeometry

end
