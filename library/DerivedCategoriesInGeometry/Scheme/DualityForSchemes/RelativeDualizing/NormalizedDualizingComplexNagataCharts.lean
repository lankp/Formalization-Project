/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/NormalizedDualizingComplexNagataCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NagataFormalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.SelfExtOnACollectionOfOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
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
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.OpenImmersionComposition
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import SchemeTheory.Descent.QuasiCoherent.SigmaSummands
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentMayerVietoris
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectUnion
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.Pullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpensOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.UniversallyCatenary
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunctionRestrict
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedStalksOfClosedPoints
public import SchemeTheory.Schemes.FibreResidueField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedAtClosedPointCharts

/-!
# Stalks and dimension functions of the normalized dualizing complex `ω_X^•`

Let `S` be a Noetherian scheme with a dualizing complex `ω_S^•`, `p : X ⟶ S` of finite type and
`ω_X^•` the dualizing complex normalized relative to `ω_S^•` ([Stacks, Tag 0AUA],
`DCAG.Duality.normalizedDualizingComplex`). Its normalization isomorphisms
`α_U : ω_X^•|_U ≅ (U → S)^! ω_S^•`, read in `D(𝒪_U)` through `(U → X)^! = (-)|_U`
([Stacks, Tag 0AU0]), give an affine open around every point on which `ω_X^•` is
`(U → S)^! ω_S^•` for a compactification of `U` over `S`. Through this chart description:

* if `x ∈ X` is a closed point over a closed point `s` and `ω_{S,s}^•` is a normalized dualizing
  complex over `𝒪_{S,s}`, then `ω_{X,x}^•` is a normalized dualizing complex over `𝒪_{X,x}`
  ([Stacks, Tag 0AWL]);
* the dimension functions satisfy `δ_X(x) - δ_S(p x) = trdeg_{κ(p x)} κ(x)` ([Stacks, Tag 0AWM]).

## Main results

* `DCAG.Duality.NormalizedOnOpens.exists_isAffine_restrict_iso_upperShriek`: the chart
  description of a complex normalized relative to `ω_S^•`.

## References

* [Stacks Project, Tag 0AWL](https://stacks.math.columbia.edu/tag/0AWL)
* [Stacks Project, Tag 0AWM](https://stacks.math.columbia.edu/tag/0AWM)
* [Stacks Project, Tag 0AUA](https://stacks.math.columbia.edu/tag/0AUA)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

namespace NormalizedOnOpens

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))
  {X S : Scheme.{u}} {p : X ⟶ S} {hp : IsFiniteTypeOverNoetherian p}
  {ωS : quasiCoherentDerivedCategoryPlusOfModel S}

/-- **The chart description of a complex normalized relative to `ω_S^•`.** Every point `x` of
`X` has an affine open neighbourhood `U` with `K|_U ≅ (U → S)^! ω_S^•` in `D(𝒪_U)`, for a
compactification of `U` over `S`: the normalization isomorphism `α_U`, read through
`(U → X)^! = (-)|_U` ([Stacks, Tag 0AU0]). -/
theorem exists_isAffine_restrict_iso_upperShriek
    (𝒦 : NormalizedOnOpens (UpperShriek.ofCompactifications c) hp ωS) (x : X) :
    haveI := hp.base_noetherian
    haveI := hp.locallyOfFiniteType
    ∃ (U : X.Opens) (_ : IsAffine U.toScheme) (_ : x ∈ U)
      (j : CompactificationOf (Over.mk (ftsHomToBase (U.ι ≫ p)).left)),
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj 𝒦.complex.obj.obj ≅
        ((schemeShriek (ftsHomToBase (U.ι ≫ p)) j).obj ωS.obj).obj) := by
  have := hp.base_noetherian
  have := hp.locallyOfFiniteType
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsAffine U.toScheme := hU
  have := hp.opens_noetherian U
  have hW : IsShriekable (U.ι ≫ p) :=
    { target_noetherian := hp.base_noetherian
      separatedFiniteType := ⟨⟨inferInstance, inferInstance⟩,
        quasiCompact_of_noetherianSpace_source _⟩ }
  exact ⟨U, hU, hxU, c (U.ι ≫ p) hW,
    ⟨(UpperShriek.shriekObjIsoDerivedRestrict c U.ι (hp.isShriekable_ι U) 𝒦.complex).symm ≪≫
      (ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso (𝒦.localIso U hW)⟩⟩

end NormalizedOnOpens

end DCAG.Duality

end
