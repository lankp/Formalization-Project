/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NewShriekPseudoFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GlueingDualizingComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StandardModelMonoidalClosed
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDualizingSlice
public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import Preliminaries.CohomologyOnSites.InternalHom.SheafHomSiteEquivalenceNaturality
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.SelfExtOnACollectionOfOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
public import Preliminaries.CohomologyOfSheaves.RelativeTorIndependentBaseChange
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedSheafHomTransposeIsIso
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional

/-!
# `f_new^!` is a pseudofunctor

Let `ω_X^•` be a chosen complex on each of the schemes considered, `D_X = R𝓗om(-, ω_X^•)` and
`f_new^! = D_X ∘ Lf^* ∘ D_Y` (`DCAG.Duality.fNewShriekStd`). For a factorisation `f ≫ g = k`,
[Stacks, Tag 0AUE] compares `k_new^! = D_X ∘ Lk^* ∘ D_Z` with
`f_new^! ∘ g_new^! = D_X ∘ Lf^* ∘ D_Y ∘ D_Y ∘ Lg^* ∘ D_Z` through the biduality
`η_Y : id ⟶ D_Y ∘ D_Y` of [Stacks, Tag 0A89] and the composition isomorphism
`Lf^* ∘ Lg^* ≅ Lk^*` of [Stacks, Tag 0D5S]. This file gives the comparison
`f_new^! ∘ g_new^! ⟶ k_new^!` (`fNewShriekCompHom`) and the unit comparison
`id ⟶ (id_X)_new^!` (`fNewShriekUnitHom`), and proves the associativity and the two unit laws of a
pseudofunctor, at every object; part (1) of [Stacks, Tag 0AUE].

## Implementation notes

The coherence laws are the abstract statements `dualConjComp_assoc`,
`dualConjUnit_comp_dualConjComp` and `map_dualConjUnit_comp_dualConjComp` about conjugates by
dualities, applied to the associativity and unit laws of the composition isomorphisms of `L(-)^*`.

## References

* [Stacks Project, Tag 0AUE](https://stacks.math.columbia.edu/tag/0AUE)
* [Stacks Project, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u

namespace DCAG.Duality

open DCAG.Duality.TwistedInverseImageDuality (Std pull stdMonoidal stdSymmetric stdMonoidalClosed
  plusCoh qcoh sheafHom bidual)
open DCAG.DerivedPullback (schemeFactorIso)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] stdMonoidal stdSymmetric stdMonoidalClosed

variable {X Y Z T : Scheme.{u}}

/-! ### The comparisons are isomorphisms on `D^+_Coh` -/

/-- `D^-_Coh(𝒪_X)` at the standard model: bounded above with coherent cohomology sheaves. -/
abbrev minusCoh (X : Scheme.{u}) : ObjectProperty (Std X) :=
  fun M => @DerivedCategoryB.derivedCategoryBMinus X.Modules _ _
    (AlgebraicGeometry.PerfectApproximation.standardModel X) (isCoherentSheaf X) M

/-- On a Noetherian scheme an object of `D^-_Coh` is pseudo-coherent ([Stacks, Tag 08E8]). -/
theorem isPseudoCoherent_of_minusCoh [IsNoetherian X] (E : Std X) (hE : minusCoh X E) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E :=
  (isPseudoCoherent_iff_boundedAbove_coherent_homology X ⟨E, fun i => by
    have : ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent := hE.2 i
    exact (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      (X := X) ((DerivedCategory.homologyFunctor X.Modules i).obj E)).1⟩).2 ⟨hE.1, hE.2⟩

/-- **`Lg^*` preserves `D^-_Coh`** for a morphism of Noetherian schemes: on Noetherian schemes
`D^-_Coh` consists of the pseudo-coherent objects of `D_QCoh` ([Stacks, Tag 08E8]), and derived
pullback preserves pseudo-coherence ([Stacks, Tag 09U7]) and `D_QCoh`. -/
theorem minusCoh_pull [IsNoetherian X] [IsNoetherian Y] (g : X ⟶ Y) (E : Std Y)
    (hE : minusCoh Y E) : minusCoh X ((pull g).obj E) := by
  have hP := AlgebraicGeometry.Scheme.Hom.isPseudoCoherent_derivedPullback g _
    (isPseudoCoherent_of_minusCoh E hE)
  have hQ := DCAG.Cohomology.ProjectionFormulaQCohCoproducts.isDQCoh_derivedPullback_obj g E
    ((TwistedInverseImageDuality.qcoh_iff_isDQCoh E).1
      (TwistedInverseImageDuality.qcoh_of_isCoherent E hE.2))
  exact (isPseudoCoherent_iff_boundedAbove_coherent_homology X ⟨(pull g).obj E, hQ⟩).1 hP

end DCAG.Duality

end
