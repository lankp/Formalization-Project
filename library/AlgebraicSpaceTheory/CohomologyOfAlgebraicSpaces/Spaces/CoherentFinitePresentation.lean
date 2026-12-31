/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationFromCoherence
public import SchemeTheory.Varieties.Geometrically.Reduced
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap

/-!
# Coherence and finite presentation

## References

* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A module on a locally Noetherian algebraic space is coherent if and only if it is of finite
presentation. -/
@[stacks 07UB "(1) and (3)"]
theorem isCoherent_iff_isFinitePresentationOnSite
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (M : Modules.{u, u} B S hS F hF) :
    IsCoherent B S hS F hF M ↔ M.IsFinitePresentationOnSite := by
  refine ⟨fun h ↦ SheafOfModules.isFinitePresentationOnSite_of_isCoherentOnSite M
      h.toIsCoherentOnSite, fun h ↦ ?_⟩
  let := h
  exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS F hF M).2
    ⟨inferInstance,
      DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteTypeOnSite M inferInstance⟩

end AlgebraicGeometry.Space
