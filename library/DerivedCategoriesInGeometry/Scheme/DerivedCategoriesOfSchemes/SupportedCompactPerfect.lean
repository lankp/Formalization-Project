/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/SupportedCompactPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.Duality.CompactGeneration.QcqsPerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStepReduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedClassicalGenerator
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
import Preliminaries.Tags.StacksAttribute

/-!
# Compact and perfect objects of `D_{QCoh,T}(𝒪_X)`

Let `X` be a quasi-compact and quasi-separated scheme and `T ⊆ X` a closed subset whose complement
is quasi-compact. An object of `D_{QCoh,T}(𝒪_X)` is compact if and only if it is perfect as an
object of `D(𝒪_X)` ([Stacks, Tag 0A9B]).

## Main results

* `DCAG.Duality.Supported.isCompactObject_iff_isPerfect_of_isClosed`: the equivalence.

## Implementation notes

The derived category is the locally small one: compactness is tested against direct sums indexed
by the morphism universe, and only there these exist.

## References

* [Stacks Project, Tag 0A9B](https://stacks.math.columbia.edu/tag/0A9B)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
* [Stacks Project, Tag 08CS](https://stacks.math.columbia.edu/tag/08CS)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated DCAG.Duality.SupportedClassicalGenerator

universe u

namespace DCAG.Duality.Supported

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (T : Set X)

/-- Let `X` be a quasi-compact and quasi-separated scheme and let `T ⊆ X` be a closed subset such
that `X ∖ T` is quasi-compact. An object of `D_{QCoh,T}(𝒪_X)` is compact if and only if it is
perfect as an object of `D(𝒪_X)` ([Stacks, Tag 0A9B]). -/
@[stacks 0A9B]
theorem isCompactObject_iff_isPerfect_of_isClosed (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    (K : DCAG.Duality.QuasiCoherentSupportedDerivedCategory X T) :
    IsCompactObject.{u} K ↔
      AlgebraicGeometry.RingedSpace.IsPerfect (X := X.toRingedSpace) K.obj := by
  refine Iff.trans (b := DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj)
    ⟨fun hK ↦ ?_, isCompactObject_of_isPerfect_quasiCoherentSupported X T K⟩
    (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace (X := X.toRingedSpace) _)
  have := hasCoproducts_quasiCoherentSupportedDerivedCategory X T
  obtain ⟨E, hE, hEc, hEgen⟩ :=
    SupportedGeneration.exists_isPerfect_isWeakTriangulatedGenerator X T hT hTc
  have hcompact :=
    (isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated E).1
      hEgen |>.1
  have hperfect :=
    triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator_locallySmall X T E hE hEgen
  exact (congrFun (hperfect.symm.trans hcompact) K).mpr hK

end DCAG.Duality.Supported
