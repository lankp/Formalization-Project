/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformFittingRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCechVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Mathlib.Data.List.TFAE
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import Preliminaries.MoreOnAlgebra.Flat.Blowup

/-!
# The rank of a strict transform

Let `F` be a finite type quasi-coherent module on an algebraic space `Bsp`, let `Z ⊆ Bsp` be the
closed subspace cut out by the `k`-th Fitting ideal sheaf of `F`, let `b : Bsp' ⟶ Bsp` be the
blowup of `Bsp` in `Z` and assume that `F` is locally free of rank `k` on the open complement
`Bsp \ Z`.  Then the strict transform of `F` is locally free of rank `k`.

## Main results

* `AlgebraicGeometry.Space.exact_app_cokernel_π`: the sections of a sheaf submodule over a chart
  are the kernel of the projection onto the cokernel.

## References

* [Stacks Project, Tag 0D0Q](https://stacks.math.columbia.edu/tag/0D0Q)
* [Stacks Project, Tag 0CZQ](https://stacks.math.columbia.edu/tag/0CZQ)
* [Stacks Project, Tag 0CZN](https://stacks.math.columbia.edu/tag/0CZN)
-/

@[expose] public section

open scoped TensorProduct

universe u v

/-! ### The geometry -/

namespace AlgebraicGeometry.Space

open CategoryTheory CategoryTheory.Limits Opposite

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! #### Local vanishing of regular functions -/

/-! #### The sections of a module over the charts of an open subspace -/

/-! #### Sections of a cokernel over a chart -/

/-- The sections of a sheaf submodule over a chart are exactly the kernel of the projection
onto the cokernel, over an arbitrary chart. -/
theorem exact_app_cokernel_π {X : AlgebraicSpaces B S hS}
    {M : Modules.{u, u} B S hS X.1 X.2} (K : M.Submodule) (V : SmallEtale B S hS X.1) :
    Function.Exact (K.ι.val.app (op V)) ((cokernel.π K.ι).val.app (op V)) := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := SheafOfModules.instAbelian _
  rw [LinearMap.exact_iff]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    ((ShortComplex.exact_cokernel K.ι).map_of_mono_of_preservesKernel
      (SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) (op V))
      inferInstance inferInstance)).symm

/-! #### From pointwise chart data to the rank of a quotient -/

/-! #### The rank of the strict transform -/

end AlgebraicGeometry.Space

end
