/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/NormalizedProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingModuleOverField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparisonCanonical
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
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpensOfShriek

/-!
# The normalized dualizing complex upstairs is the twisted inverse image of the one downstairs

Let `S` be Noetherian with a dualizing complex `ω_S^•`, and `f : X ⟶ Y` a morphism of schemes of
finite type over `S`, separated. For the upper shriek formalism of a choice of compactifications,
let `ω_X^•` and `ω_Y^•` be the dualizing complexes normalized relative to `ω_S^•`. By
[Stacks, Tag 0AUB], `ω_X^•` is normalized relative to `ω_Y^•`; so is `f^! ω_Y^•`, `X` being
separated over `Y`; so the two are uniquely isomorphic by [Stacks, Tag 0AU7] over the base `Y`.
When `f` is proper, `f^!` is the right adjoint `a` of `Rf_*`, which gives
`a(ω_Y^•) ≅ ω_X^•` ([Stacks, Tag 0AUD]).

Over a field `k` with `ω_S^• = k[0]`, the normalized complex gives the dualizing module
`ω_X = H^{-dim(X)}(ω_X^•)` of [Stacks, Tag 0AWJ], and for `X` separated over `S` the normalized
complex is `(X → S)^! ω_S^•` ([Stacks, Tag 0AUE], closing remark).

## References

* [Stacks Project, Tag 0AUD](https://stacks.math.columbia.edu/tag/0AUD)
* [Stacks Project, Tag 0AUB](https://stacks.math.columbia.edu/tag/0AUB)
* [Stacks Project, Tag 0AU7](https://stacks.math.columbia.edu/tag/0AU7)
* [Stacks Project, Tag 0AUE](https://stacks.math.columbia.edu/tag/0AUE)
* [Stacks Project, Tag 0AWJ](https://stacks.math.columbia.edu/tag/0AWJ)
* [Stacks Project, Tag 0B6X](https://stacks.math.columbia.edu/tag/0B6X)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u w w'

namespace DCAG.Duality

/-! ### Schemes of finite type over a field -/

section Field

variable {k : Type u} [Field k]

/-- `k[0]` is a dualizing complex on `Spec(k)`. -/
theorem isDualizingComplex_derivedStructureSheafPlus_of_field (k : Type u) [Field k] :
    haveI := isNoetherian_spec_of_field k
    IsDualizingComplex (derivedStructureSheafPlus (Spec (.of k))).obj.obj := by
  have := isNoetherian_spec_of_field k
  exact isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso
    ((twistedInverseImageIdIso (Spec (.of k))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 _))).app _))
    (isDualizingComplex_relativeDualizingComplex_of_isProper (𝟙 (Spec (.of k))))

end Field

end DCAG.Duality

end
