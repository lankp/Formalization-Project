/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedCoherentEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissage
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedFiniteTypeOnCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteTypeDescent
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Coherent modules on a scheme and on its algebraic space

## References

* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The algebraic space of a locally Noetherian scheme is locally Noetherian. -/
theorem hasEtaleLocalProperty_yoneda_isLocallyNoetherian
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)] :
    HasEtaleLocalProperty B S hS (yoneda.obj U) (fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
  hasEtaleLocalProperty_of_representable B S hS _ _ U (Iso.refl _) inferInstance

/-- Let `T` be a locally Noetherian scheme. A quasi-coherent module on `T` is coherent if and only
if the module that it defines on the algebraic space of `T` is. -/
theorem isCoherent_representedQuasicoherentSchemeEquivalence_iff
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (M : (SheafOfModules.isQuasicoherent
      ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory) :
    IsCoherent B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj M).obj ↔
      SheafOfModules.IsCoherent M.obj := by
  have : Fact (HasEtaleLocalProperty B S hS (yoneda.obj U)
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hasEtaleLocalProperty_yoneda_isLocallyNoetherian B S hS U⟩
  have : SheafOfModules.IsQuasicoherent M.obj := M.property
  refine (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨-, hft⟩
    have h2 := DCAG.SheafOfModules.FiniteTypeTransport.isFiniteTypeOnSite_of_reindex
      (J' := SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U)
      (representedSchemeStructureSheaf B S hS U) _
      (DCAG.SheafOfModules.isFiniteTypeOnSite_of_presheaf_isFiniteType _ hft)
    have := AlgebraicGeometry.SmallEtale.isFiniteType_of_isFiniteTypeOnSite_associatedModule
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property M.obj h2
    exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
      M.obj
  · intro h
    obtain ⟨-, hft⟩ :=
      DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M.obj
    exact ⟨((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj M).property,
      DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteTypeOnSite _
        (isFiniteTypeOnSite_representedQuasicoherentSchemeEquivalence B S hS U M.obj M.property
          hft)⟩

end AlgebraicGeometry.Space
