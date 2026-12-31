/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionUpperShriekDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ModuleVanishingOnCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenPushforwardAdjunction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.WeakGeneration
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierAdjunctionModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.AffineRightAdjointDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.LeftComparisonAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictFunctorInjectives
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapDerivedCategorySquare
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.IdealSheafRestrict.Basic
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic

/-!
# Dualizing complexes on quasi-compact schemes are bounded below

A dualizing complex on a quasi-compact locally Noetherian scheme is, on each affine open, the
complex of sheaves of a dualizing complex over a ring, which is bounded.

## Main results

* `DCAG.Duality.isBoundedBelow_of_isDualizingComplex`: a dualizing complex on a quasi-compact
  locally Noetherian scheme is bounded below.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.Duality

/-- The cohomology of a dualizing complex on an affine open vanishes in low degrees. -/
private theorem exists_isZero_restrict_homology {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] (K : DerivedCategory X.Modules)
    (hK : IsDualizingComplex K) (U : X.affineOpens) : ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      IsZero ((Scheme.Modules.restrictFunctor U.1.ι).obj
        ((DerivedCategory.homologyFunctor X.Modules n).obj K)) := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let := HasDerivedCategory.standard U.1.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U.1))
  obtain ⟨ω, hω, ⟨e⟩⟩ := hK U.1 U.2
  obtain ⟨n₀, hn₀⟩ := Dualizing.isBoundedBelow_of_bounded.{u, u} ω hω.bounded
  refine ⟨n₀, fun n hn ↦ ?_⟩
  let F := tilde.functor Γ(X, U.1) ⋙ Scheme.Modules.restrictFunctor U.2.isoSpec.hom
  exact (((F.map_isZero (hn₀ n hn)).of_iso ((F.mapDerivedCategoryHomologyIso n).app ω)).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e)).of_iso
      (((Scheme.Modules.restrictFunctor U.1.ι).mapDerivedCategoryHomologyIso n).app K).symm

/-- A dualizing complex on a quasi-compact locally Noetherian scheme is bounded below. -/
theorem isBoundedBelow_of_isDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [HasDerivedCategory.{w} X.Modules] (K : DerivedCategory X.Modules)
    (hK : IsDualizingComplex K) : DerivedCategoryB.IsBoundedBelow K := by
  choose N hN using exists_isZero_restrict_homology K hK
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U.1 : Set X))
    (fun U ↦ U.1.isOpen) (by
      intro x _
      have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  refine ⟨-∑ U ∈ t, |N U|, fun n hn ↦ ?_⟩
  refine DCAG.DerivedQCoh.isZero_schemeModules_of_cover _ (fun U : t ↦ U.1.1) ?_
    (fun U ↦ hN U.1 n ?_)
  · apply top_unique
    intro x _
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  · have h := Finset.single_le_sum (f := fun U ↦ |N U|) (fun U _ ↦ abs_nonneg (N U)) U.2
    have := neg_abs_le (N U.1)
    lia

end DCAG.Duality
