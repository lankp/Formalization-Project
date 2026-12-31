/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProjectiveCompletionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelSheafData
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.BigSiteColimits.AffineLocalSpanning
public import SchemeTheory.Descent.BigSiteColimits.AffineLocallySpannedDischarge
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement

/-!
# The module `ℰ ⊕ 𝒪`

## Main definitions

* `AlgebraicGeometry.Space.addUnit`, `AlgebraicGeometry.Space.addUnitInr`: the module `ℰ ⊕ 𝒪` on an
  algebraic space and the inclusion of `𝒪`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0ERW
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)

/-- The module `ℰ ⊕ 𝒪` on an algebraic space. -/
abbrev addUnit (E : Modules.{u, u} B S hS F hF) : Modules.{u, u} B S hS F hF :=
  E ⊞ SheafOfModules.unit _

/-- The inclusion of `𝒪` in `ℰ ⊕ 𝒪`. -/
def addUnitInr (E : Modules.{u, u} B S hS F hF) : SheafOfModules.unit _ ⟶ addUnit hF E :=
  biprod.inr

end AlgebraicGeometry.Space

end
