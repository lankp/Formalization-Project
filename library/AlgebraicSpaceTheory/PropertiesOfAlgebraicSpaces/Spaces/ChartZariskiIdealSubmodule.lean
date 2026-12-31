/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartZariskiIdealSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartIdealPowerFactorIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartSchemeModuleSectionsNaturality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitInjective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartIdealSupportUnitLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescentSingleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.SmallEtaleQuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleFaithfullyFlatDescent
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleQuasicoherentAbelian
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleFinitePresentation
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleAbelian

/-!
# The Zariski restriction of a sheaf of ideals of an algebraic space, as a submodule of `𝒪_A`

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, let `N ⊆ 𝒪_X` be a
sheaf of ideals on the small étale site of `X` and let `A` be an étale scheme chart of `X`.

## Main definitions

* `AlgebraicGeometry.Space.chartZariskiIdealSheaf`: the Zariski restriction of a sheaf of ideals of
  `𝒪_X` to an étale scheme chart, as a submodule of `𝒪_A`, with ideal of sections
  `AlgebraicGeometry.Space.openChartIdeal` over a Zariski open `W`.

## Main results

* `AlgebraicGeometry.Space.chartSectionsRingHom_restrict`: the comparison of scalars is natural in
  the Zariski open.
* `AlgebraicGeometry.Space.mem_openChartIdeal_iff_chartSectionsRingHom_mem`: a regular function on
  `W` lies in the ideal which the chart inherits exactly when its image under the comparison of
  scalars is a section of `N` over the étale chart cut out by `W`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Naturality of the comparison of scalars -/

/-- The comparison of scalars `AlgebraicGeometry.Space.chartSectionsRingHom` is natural in the
Zariski open `W` of the chart. -/
theorem chartSectionsRingHom_restrict (A : SmallEtale B S hS X.1)
    {W' W : (chartScheme A).Opens} (f : W' ⟶ W)
    (r : (chartScheme A).ringCatSheaf.obj.obj (op W)) :
    chartSectionsRingHom B S hS X A W'
        (((chartScheme A).ringCatSheaf.obj.map f.op).hom r) =
      ((structureRingSheaf B S hS X).obj.map
          ((chartComparisonFunctor B S hS X A).map f).op).hom
        (chartSectionsRingHom B S hS X A W r) :=
  congrArg (fun φ : (chartScheme A).ringCatSheaf.obj.obj (op W) ⟶
      (structureRingSheaf B S hS X).obj.obj (op (openChartOfComparison B S hS X A W')) ↦
    φ.hom r) ((chartComparisonRingMap B S hS X A).hom.naturality f.op)

/-! ### The ideal which a Zariski open of the chart inherits -/

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-- A regular function on a Zariski open `W` of the chart's scheme lies in
`AlgebraicGeometry.Space.openChartIdeal` exactly when the comparison of scalars carries it into the
ideal of sections of `N` over the étale chart which `W` cuts out. -/
theorem mem_openChartIdeal_iff_chartSectionsRingHom_mem (A : SmallEtale B S hS X.1)
    (W : (chartScheme A).Opens)
    (r : Γ(chartScheme A, W)) :
    r ∈ openChartIdeal B S hS X N A W ↔
      chartSectionsRingHom B S hS X A W r ∈
        N.obj (op (openChartOfComparison B S hS X A W)) := by
  refine ⟨fun hr ↦ (map_chartSectionsRingHom_openChartIdeal B S hS X N A W).le
    (Ideal.mem_map_of_mem _ hr), fun hr ↦ ?_⟩
  have hmem := Ideal.mem_map_of_mem (openChartTopRingHom B S hS X A W) hr
  rw [openChartTopRingHom_chartSectionsRingHom B S hS X A W r] at hmem
  rwa [openChartIdeal_eq_map_chartSectionIdeal B S hS X N A W]

/-- Restriction to a smaller open maps `AlgebraicGeometry.Space.openChartIdeal` into itself. -/
theorem mem_openChartIdeal_restrict (A : SmallEtale B S hS X.1)
    {W' W : (chartScheme A).Opens} (f : W' ⟶ W) (r : Γ(chartScheme A, W))
    (hr : r ∈ openChartIdeal B S hS X N A W) :
    ((chartScheme A).ringCatSheaf.obj.map f.op).hom r ∈ openChartIdeal B S hS X N A W' := by
  refine (mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X N A W' _).2 ?_
  rw [chartSectionsRingHom_restrict B S hS X A f r]
  exact N.map_mem ((chartComparisonFunctor B S hS X A).map f).op
    ((mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X N A W r).1 hr)

/-- If the restriction of a regular function `r` on `W` to a smaller open `W'` lies in
`AlgebraicGeometry.Space.openChartIdeal`, then the comparison of scalars of `r`, restricted along
the induced morphism of étale charts, is a section of `N`. -/
theorem chartSectionsRingHom_restrict_mem (A : SmallEtale B S hS X.1)
    {W' W : (chartScheme A).Opens} (f : W' ⟶ W) (r : Γ(chartScheme A, W))
    (hr : ((chartScheme A).ringCatSheaf.obj.map f.op).hom r ∈
      openChartIdeal B S hS X N A W') :
    ((structureRingSheaf B S hS X).obj.map
        ((chartComparisonFunctor B S hS X A).map f).op).hom
          (chartSectionsRingHom B S hS X A W r) ∈
      N.obj (op (openChartOfComparison B S hS X A W')) := by
  rw [← chartSectionsRingHom_restrict B S hS X A f r]
  exact (mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X N A W' _).1 hr

/-! ### The restriction as a submodule of the structure sheaf of the chart -/

/-- The Zariski restriction of a sheaf of ideals `N` of `𝒪_X` to an étale scheme chart `A`, as a
submodule of `𝒪_A`. Its sections over `W` are `AlgebraicGeometry.Space.openChartIdeal`. -/
noncomputable def chartZariskiIdealSheaf (A : SmallEtale B S hS X.1) :
    (SheafOfModules.unit (chartScheme A).ringCatSheaf).Submodule where
  obj W := openChartIdeal B S hS X N A W.unop
  map g := fun r hr ↦ mem_openChartIdeal_restrict B S hS X N A g.unop r hr
  isSheaf {W} s hs :=
    (mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X N A W.unop s).2
      (N.isSheaf _
        (SmallEtale.mem_topology_openChartOfComparison_of_forall_nbhd B S hS X A _
          fun x hx ↦
            let ⟨V, f, hf, hxV⟩ := hs x hx
            ⟨V, leOfHom f, hxV,
              chartSectionsRingHom_restrict_mem B S hS X N A f s hf⟩))

end AlgebraicGeometry.Space
