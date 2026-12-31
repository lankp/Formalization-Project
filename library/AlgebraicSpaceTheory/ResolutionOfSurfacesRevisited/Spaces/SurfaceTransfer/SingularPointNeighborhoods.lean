/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SurfaceTransfer/SingularPointNeighborhoods.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuasiCompactDiagonalQuasiAffine
public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AffineElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationAtlasChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.OpenCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularOfStalkIso
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.RegularAlterationImpliedProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.LocalProperties.RegularGerm
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.ResolutionOfSurfaces.ImpliedProperties.LocalDomain
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence
public import SchemeTheory.TopologiesOnSchemes.FppfAdicCompletion
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic

/-!
# The dimension of an étale chart

## Main results

* `AlgebraicGeometry.Space.topologicalKrullDim_le_dimension_of_etale`: it is at most that of the
  algebraic space

## References

* [Stacks Project, Tag 04N5](https://stacks.math.columbia.edu/tag/04N5)
* [Stacks Project, Tag 0BHY](https://stacks.math.columbia.edu/tag/0BHY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `a : h_U ⟶ X` be étale.  The Krull dimension of the scheme `U` is at most the dimension of
`X`. -/
theorem topologicalKrullDim_le_dimension_of_etale {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤ dimension B S hS X hX := by
  have hsup : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) =
      ⨆ u, topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U) u :=
    TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt _
  rw [hsup]
  refine iSup_le fun u ↦ ?_
  rw [← schemePointRepresentative_point B S hS U u, ← dimensionAtPoint_eq_of_etale_chart B S hS X
    hX _ U a ha (schemePointRepresentative B S hS U u) rfl]
  exact le_iSup (dimensionAtPoint B S hS X hX) _

end AlgebraicGeometry.Space
