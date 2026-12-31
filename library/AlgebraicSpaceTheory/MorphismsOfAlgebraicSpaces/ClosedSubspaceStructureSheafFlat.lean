/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/HilbertFamilyStructureSheafDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.IdealQuotientFinitePresentation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafDirectImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceQuotientQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedFiniteTypeOnCharts
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The structure sheaf of a flat closed subspace

Let `X` be an algebraic space over `T` and $i \colon Z \to X$ a closed subspace.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_chartDirectImage_structureSheafModule`: the support of
  $i_*\mathcal{O}_Z$ is `Z`.
* `AlgebraicGeometry.Space.isFlatOver_pushforwardStructureSheaf_of_isFlat`: if `Z` is flat over `T`,
  then so is $i_*\mathcal{O}_Z$.

## References

* [Stacks Project, Tag 0D00](https://stacks.math.columbia.edu/tag/0D00)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.RingedSpace

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Comparison

variable (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- The direct image $i_*\mathcal{O}_Z$ along the inclusion of a closed subspace `Z` is the one
computed on the base changes of the étale charts. -/
def pushforwardStructureSheafIsoChartDirectImage :
    pushforwardStructureSheaf B S hS X Z ≅
      chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
        (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩) :=
  modulePushforwardIsoChartDirectImage B S hS (subspaceInclusion B S hS X Z) Z.2.2 _

/-- The direct image of the structure sheaf of a closed subspace, computed on étale charts, is
quasi-coherent. -/
instance isQuasicoherentOnSite_chartDirectImage_structureSheafModule :
    (chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
      (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩)).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (pushforwardStructureSheafIsoChartDirectImage B S hS X Z)
    (isQuasicoherentOnSite_pushforwardStructureSheaf B S hS X Z)

/-- The support of $i_*\mathcal{O}_Z$ is the image of `Z` in the points of `X`. -/
theorem supportOfSheaf_chartDirectImage_structureSheafModule :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        (chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
          (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩))) =
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact supportOfSheaf_smallEtaleAbelianPushforward_subset B S hS
      (subspaceInclusion B S hS X Z) Z.2.2
      ((SheafOfModules.toSheaf _).obj (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩))
  · exact range_subset_supportOfSheaf_chartDirectImage_structureSheafModule B S hS
      (subspaceInclusion B S hS X Z) Z.2.2

end Comparison

section Flatness

variable {X T : AlgebraicSpaces B S hS} (Z : ClosedSubspaces B S hS X.1)

/-- If a closed subspace `Z` of `X` is flat over `T`, then $i_*\mathcal{O}_Z$, computed on étale
charts, is flat over `T`. -/
theorem isFlatOver_chartDirectImage_structureSheafModule_of_isFlat (g : X ⟶ T)
    (hZ : IsFlat B S hS (Z.1.ι ≫ g.hom)) :
    IsFlatOver B S hS X.property g.hom
      (chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
        (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩)) := by
  intro d u
  obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS d.U.obj.left u
  obtain ⟨xbar, hxbar⟩ := exists_geometricRepresentative B S hS X.1
    (pointsMap B S hS (yoneda.obj d.U.obj.left) d.U.obj.hom
      (p.class B S hS (yoneda.obj d.U.obj.left)))
  obtain ⟨q, hq, hu⟩ := exists_chartLift_of_chartPoint B S hS X.2 xbar d.U u ⟨p, hp, hxbar.symm⟩
  subst hu
  refine (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS g _
    ⟨d.U, q, hq⟩ d.V d.g d.comm).2 ?_
  by_cases hmem : xbar.image ∈ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)
  · obtain ⟨zbar, hz⟩ := exists_geometricPoint_map_eq_of_mem_range B S hS
      (subspaceInclusion B S hS X Z) Z.2.2 xbar hmem
    rw [← hz]
    exact (isFlat_comp_iff_isFlatOverAtGeometricPoint_chartDirectImage B S hS
      (subspaceInclusion B S hS X Z) Z.2.2 g).1 hZ zbar
  · refine isFlatOverAtGeometricPoint_of_subsingleton_geometricModuleStalk B S hS g _ xbar ?_
    rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    refine hmem ?_
    rw [← supportOfSheaf_chartDirectImage_structureSheafModule B S hS X Z]
    exact (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X _ xbar.image).2
      ⟨xbar, rfl, hnt⟩

/-- **Flat closed subspaces.**  If a closed subspace `Z` of `X` is flat over `T`, then the module
$i_*\mathcal{O}_Z$ on `X` is flat over `T`. -/
theorem isFlatOver_pushforwardStructureSheaf_of_isFlat (g : X ⟶ T)
    (hZ : IsFlat B S hS (Z.1.ι ≫ g.hom)) :
    IsFlatOver B S hS X.property g.hom (pushforwardStructureSheaf B S hS X Z) :=
  IsFlatOver.of_iso B S hS X.property
    (pushforwardStructureSheafIsoChartDirectImage B S hS X Z).symm
    (isFlatOver_chartDirectImage_structureSheafModule_of_isFlat B S hS Z g hZ)

end Flatness

end AlgebraicGeometry.Space
