/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedPushforwardPullbackTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLawNaturality
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion

/-!
# The structure sheaf in the derived category of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.structureDerived`: the structure sheaf in degree `0`

## References

* [Stacks Project, Tag 08IJ](https://stacks.math.columbia.edu/tag/08IJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)
open scoped CategoryTheory.Prod

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The structure sheaf of an algebraic space `X`, as an object of `D(𝒪_X)` in degree `0`. -/
abbrev structureDerived (X : AlgebraicSpaces B S hS) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X))

end AlgebraicGeometry.Space
