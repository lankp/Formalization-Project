/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NormalizedOnOpensOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpens
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingBaseChange.FibreDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexAffineCover
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NagataFormalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.SelfExtOnACollectionOfOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.OpenImmersionComposition
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import SchemeTheory.Descent.QuasiCoherent.SigmaSummands
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentMayerVietoris
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectUnion
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.Pullback

/-!
# Normalized dualizing complexes restrict along an open immersion

Let `(S, ω_S^•)` be as in Situation [Stacks, Tag 0AU4], let `j : X ⟶ Y` be an open immersion of
schemes of finite type over `S`, and let `ω_X^•`, `ω_Y^•` be the dualizing complexes normalized
relative to `ω_S^•`. Then there is a canonical isomorphism `ω_X^• ≅ ω_Y^•|_X`
([Stacks, Tag 0AUC]).

The restriction `j^! ω_Y^•` is itself normalized relative to `ω_S^•`: an open `W ⊆ X` separated
over `S` is identified by `j` with the open `j(W) ⊆ Y`, and `α_W` is `α_{j(W)}` transported along
`W ≅ j(W)` by the comparisons of [Stacks, Tag 0ATX]. Uniqueness of normalized complexes
([Stacks, Tag 0AU7]) then gives the unique isomorphism `ω_X^• ≅ j^! ω_Y^•` compatible with the
normalizations, and `j^!` is restriction ([Stacks, Tag 0AU0]).

## Main definitions

* `DCAG.Duality.NormalizedOnOpens.isoDerivedRestrictNagata`: **[Stacks, Tag 0AUC]**, the
  canonical isomorphism `ω_X^• ≅ ω_Y^•|_X` in `D(𝒪_X)`.

## Main results

* `DCAG.Duality.NormalizedOnOpens.existsUnique_iso_shriekOfIsOpenImmersion_nagata`:
  **[Stacks, Tag 0AUC]**, exactly one isomorphism `ω_X^• ≅ j^! ω_Y^•` is compatible with the
  normalizations on every open of `X` separated over `S`.

## References

* [Stacks Project, Tag 0AUC](https://stacks.math.columbia.edu/tag/0AUC)
* [Stacks Project, Tag 0AU7](https://stacks.math.columbia.edu/tag/0AU7)
* [Stacks Project, Tag 0AU0](https://stacks.math.columbia.edu/tag/0AU0)
* [Stacks Project, Tag 0AUA](https://stacks.math.columbia.edu/tag/0AUA)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v v'

namespace DCAG.Duality

namespace UpperShriek

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))

/-- For an open immersion `j : X ⟶ Y`, `j^! K` of the formalism of compactifications is the
derived restriction `K|_X` of `K`, as objects of `D(𝒪_X)` ([Stacks, Tag 0AU0]). -/
def shriekObjIsoDerivedRestrict {X Y : Scheme.{u}} (j : X ⟶ Y) (hj : IsShriekable j)
    [IsOpenImmersion j] (K : quasiCoherentDerivedCategoryPlusOfModel Y) :
    (((ofCompactifications c).shriek j hj).obj K).obj.obj ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj K.obj.obj :=
  (ObjectProperty.ι _).mapIso ((shriekOfIsoOfIsOpenImmersion c j hj).app K) ≪≫
    (OpenImmersion.restrictedDerivedRestrictCompιIso j).app K.obj

end UpperShriek

end DCAG.Duality

end
