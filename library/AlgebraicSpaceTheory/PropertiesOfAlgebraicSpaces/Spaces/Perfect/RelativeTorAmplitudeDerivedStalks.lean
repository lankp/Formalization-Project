/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeTorAmplitudeDerivedStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.ModulesOnSites.Sheaf.StalkBaseChangeMate
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic

/-!
# Stalks of the restriction of scalars to the inverse image of the structure sheaf

## Main definitions

* `AlgebraicGeometry.Space.scalarRestrictionStalkIso`: for a morphism `f : X ⟶ Y` of algebraic
  spaces, the stalk of a module with scalars restricted along `f⁻¹𝒪_Y ⟶ 𝒪_X` is the stalk of the
  module with scalars restricted.

## References

* [Stacks Project, Tag 0DL2](https://stacks.math.columbia.edu/tag/0DL2)
* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- For a morphism `f : X ⟶ Y` and a geometric point `x` of `X`, the stalk at `x` of an `𝒪_X`-module
with scalars restricted along `f⁻¹𝒪_Y ⟶ 𝒪_X` is the stalk of the module with scalars restricted
along the map of stalks, naturally in the module. -/
def scalarRestrictionStalkIso :
    scalarRestriction B S hS f ⋙
        DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
          (inverseImageRingedSite B S hS f).O ≅
      DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O ⋙
        ModuleCat.restrictScalars (DCAG.SitePointBaseChange.stalkRingHom
          (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom
          (etaleSitePoint B S hS X.1 x X.2)) :=
  DCAG.Sheaves.StalkPullback.restrictScalarsSheafStalkNatIso (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom
    (DCAG.SheafOfModules.Tensor.ringSheaf (inverseImageRingedSite B S hS f).O).property
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).property


end AlgebraicGeometry.Space
