/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ReasonableDenseSchematicLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusBoundedChart
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint

/-!
# The dense schematic locus of a reasonable algebraic space

A reasonable algebraic space has a dense open subspace that is a scheme.

## Main results

* `AlgebraicGeometry.Space.exists_denseRange_isRepresentable_isOpenSubspace_of_isReasonableSpace`:
  the dense open subscheme

## References

* [Stacks Project, Tag 03JI](https://stacks.math.columbia.edu/tag/03JI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the composite of `ψ : U ⟶ Y` with the inclusion of a subpresheaf `Y` of `X` has universally
bounded fibres, then `ψ` has universally bounded fibres. -/
theorem hasUniversallyBoundedFibers_of_factorsThrough
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y : Subfunctor X} {U : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X} {ψ : yoneda.obj U ⟶ Y.toFunctor} (hfac : ψ ≫ Y.ι = φ)
    (hφ : HasUniversallyBoundedFibers B S hS U φ) :
    HasUniversallyBoundedFibers B S hS U ψ := by
  subst hfac
  obtain ⟨n, hn⟩ := hφ
  refine ⟨n, fun k _ T e ξ ↦ ?_⟩
  obtain ⟨V, p, i, r, hrn, hrank, hsq⟩ := hn k T e (ξ ≫ Y.ι)
  exact ⟨V, p, i, r, hrn, hrank, isPullback_of_comp_mono Y.ι hsq⟩

/-- A reasonable algebraic space has a dense open subspace that is a scheme. -/
@[stacks 03JI]
theorem exists_denseRange_isRepresentable_isOpenSubspace_of_isReasonableSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hreasonable : IsReasonableSpace B S hS X) :
    ∃ G : Subfunctor X, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
      DenseRange (pointsMap B S hS G.toFunctor G.ι) := by
  refine exists_denseRange_isRepresentable_isOpenSubspace_of_isAlgebraicSpace B S hS hX ?_
  rintro G hG ⟨_, x, rfl⟩
  obtain ⟨U, φ, hU, hφ, u, rfl⟩ := exists_affine_etale_chart_at_point B S hS G.toFunctor hG.1 x
  have hφG := (isMultiplicative_presheaf_etale B S hS).comp_mem _ _ hφ
    (presheaf_etale_of_isOpenImmersion B S hS hG.2)
  obtain ⟨Y, ψ, hY, hfac, hψs, hψe, hrange⟩ := exists_isOpenSubspace_etaleImage B S hS hX U
    (φ ≫ G.ι) hφG
  obtain ⟨L, hL, hLrep, hLdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_boundedAffineChart B S hS
    hY.1 hU ψ hψs hψe (hasUniversallyBoundedFibers_of_factorsThrough B S hS hfac
      (hreasonable U hU _ hφG))
  have : Nonempty (points B S hS Y.toFunctor) := ⟨pointsMap B S hS _ ψ u⟩
  obtain ⟨l⟩ := hLdense.nonempty
  have hrangeL := range_pointsMap_ι_range B S hS (L.ι ≫ Y.ι)
  refine ⟨Subfunctor.range (L.ι ≫ Y.ι), le_of_range_pointsMap_ι_subset B S hS hG ?_,
    isOpenSubspace_subfunctorRange B S hS hL.1 (isOpenImmersion_comp B S hS _ _ hL.2 hY.2),
    isRepresentable_of_natIso _ (asIso (Subfunctor.toRange (L.ι ≫ Y.ι))), hrangeL ▸ ⟨_, l, rfl⟩⟩
  rw [hrangeL, pointsMap_comp]
  refine (Set.range_comp_subset_range _ _).trans (hrange.le.trans ?_)
  rw [pointsMap_comp]
  exact Set.range_comp_subset_range _ _

end AlgebraicGeometry.Space

end
