/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativeDescentHomDescentZariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeDescentHomDescentModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Continuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSchemeStructureSharp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# The conclusion of Stacks 0DKV on an affine model, read on the Zariski sites

The affine case of the proof of Stacks 0DKV is "the case of schemes", Stacks 0DI7, read through
Stacks 071Q. After
`AlgebraicGeometry.Space.RelativeDescentSituation.homDescent_of_modelHomDescent` the conclusion of
the tag for a situation with affine `X₀` is
`AlgebraicGeometry.Space.RelativeDescentSituation.ModelHomDescent`, a statement about the small
étale derived pullbacks along the represented morphisms `h_q : h_W ⟶ h_{Z'}` of a system of
objects of the big fppf site.  This file compares it with the same statement for the
Zariski derived pullbacks along the underlying morphisms of schemes,
`AlgebraicGeometry.Space.RelativeDescentSituation.ZariskiModelHomDescent`, which is the shape of
the conclusion of Stacks 0DI7.

The comparison runs through the associated-module functor `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` of
Stacks 03DU (4) and needs `ε^*` to intertwine the two derived pullbacks *coherently*: an
identification `L(h_g)^* ∘ ε^* ≅ ε^* ∘ Lg^*` for every morphism `g` of the site, compatible with
the composition isomorphisms of Stacks 0D6D on the small étale sites and of Stacks 0D5S on the
Zariski sites.  That datum is
`AlgebraicGeometry.Space.RepresentedDerivedPullbackComparison`.

## Main definitions

* `AlgebraicGeometry.Space.zariskiEtaleDerived`: `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})`.

## Implementation notes

Everything is stated for an arbitrary pseudofunctoriality datum `P`, not at
`AlgebraicGeometry.Space.DerivedPullbackComposition.canonical`: with `canonical` written out the
kernel has to compare the abelian structures on the module categories of represented spaces
that instance search finds here with those `canonical` was elaborated with, and times out.  The
instance environment is that of `RelativeDescentHomDescentModel.lean`, so that `ModelHomDescent`
is read with the same instances.

## References

* [Stacks Project, Tag 0DKV](https://stacks.math.columbia.edu/tag/0DKV)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u v

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 6000] preadditive_smallEtaleModules_model

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

/-- `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` for an object `T` of the big fppf site, the functor induced on
derived categories by the exact associated-module functor; it is
`AlgebraicGeometry.Space.representedDerivedAssociatedModule`, with the category of
`𝒪_{h_T}`-modules spelled as the source of the derived pullback of the small étale ringed topos. -/
def zariskiEtaleDerived (T : BigFppfOver B S hS) :
    DerivedCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)) :=
  (representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategory

end AlgebraicGeometry.Space

end
