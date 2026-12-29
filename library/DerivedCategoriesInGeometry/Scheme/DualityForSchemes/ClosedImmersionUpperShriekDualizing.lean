/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionUpperShriekDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOnSpaces.LocalCohomology.CoherentPushforwardCriterion.ClosedImmersionStalkVanishing
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.LocalCohomologyExcision
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import SchemeTheory.PropertiesOfSchemes.AffineSections
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DerivedCoextensionIsDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHomLocallySmall
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapDerivedCategorySquare
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCoherator
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentComplexDevissage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper

/-!
# The upper shriek of a dualizing complex along a closed immersion is dualizing

Let `i : Z ⟶ W` be a closed immersion into a quasi-compact locally Noetherian scheme (for
instance a morphism of `FTS_S` in Situation 48.16.1 whose underlying morphism is a closed
immersion). If `K` is a dualizing complex on `W`, then `i^! K` is a dualizing complex on `Z`.
This is the closed-immersion step of the proof of [Stacks, Tag 0AA3]: by
[Stacks, Tag 0AA2] / [Stacks, Tag 0A9X] `i^! = R ℰom(𝒪_Z, -)` on bounded-below objects, and
`R ℰom(𝒪_Z, K)` is dualizing locally by [Stacks, Tag 0A78] part (2) and [Stacks, Tag 0AX0]
(`DCAG.Duality.ClosedImmersionRestriction.isDualizingComplex_locallySmall_derivedSheafHom`).

The one input this file adds is that a dualizing complex on a quasi-compact scheme is bounded
below: over each affine open it is the associated sheaf of a dualizing complex over the ring,
which is bounded ([Stacks, Tag 0A7B]), and finitely many affine opens cover the scheme. So no
boundedness is assumed of `K`, as in the source.

## Main results

* `DCAG.Duality.isBoundedBelow_of_isDualizingComplex`: a dualizing complex on a quasi-compact
  locally Noetherian scheme is cohomologically bounded below.

## References

* [Stacks Project, Tag 0AA3](https://stacks.math.columbia.edu/tag/0AA3)
* [Stacks Project, Tag 0AA2](https://stacks.math.columbia.edu/tag/0AA2)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0A78](https://stacks.math.columbia.edu/tag/0A78)
* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.Duality

/-- **A dualizing complex on a quasi-compact locally Noetherian scheme is bounded below.** Over
an affine open `U` it is the associated sheaf of a dualizing complex `ω` over `Γ(X, U)`, which is
bounded, so the cohomology sheaves of `K|_U` vanish in degrees below a bound depending on `U`;
finitely many affine opens cover `X`, and a module vanishing on each member of an open cover
vanishes. -/
theorem isBoundedBelow_of_isDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [HasDerivedCategory.{w} X.Modules] (K : DerivedCategory X.Modules)
    (hK : IsDualizingComplex K) : DerivedCategoryB.IsBoundedBelow K := by
  have hloc : ∀ U : X.affineOpens, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      IsZero ((Scheme.Modules.restrictFunctor U.1.ι).obj
        ((DerivedCategory.homologyFunctor X.Modules n).obj K)) := by
    intro U
    have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    let := HasDerivedCategory.standard U.1.toScheme.Modules
    let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U.1))
    obtain ⟨ω, hω, ⟨e⟩⟩ := hK U.1 U.2
    obtain ⟨n₀, hn₀⟩ := Dualizing.isBoundedBelow_of_bounded.{u, u} ω hω.bounded
    refine ⟨n₀, fun n hn => ?_⟩
    let F := tilde.functor Γ(X, U.1) ⋙ Scheme.Modules.restrictFunctor U.2.isoSpec.hom
    exact (((F.map_isZero (hn₀ n hn)).of_iso ((F.mapDerivedCategoryHomologyIso n).app ω)).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)).of_iso
        (((Scheme.Modules.restrictFunctor U.1.ι).mapDerivedCategoryHomologyIso n).app K).symm
  choose N hN using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.isOpen) (by
      intro x _
      have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  refine ⟨-∑ U ∈ t, |N U|, fun n hn => ?_⟩
  refine DCAG.DerivedQCoh.isZero_schemeModules_of_cover _ (fun U : t => U.1.1) ?_
    (fun U => hN U.1 n ?_)
  · apply top_unique
    intro x _
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  · have h := Finset.single_le_sum (f := fun U => |N U|) (fun U _ => abs_nonneg (N U)) U.2
    have := neg_abs_le (N U.1)
    omega

end DCAG.Duality

end
