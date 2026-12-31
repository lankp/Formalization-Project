/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NewShriekPseudoFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GlueingDualizingComplexes
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StandardModelMonoidalClosed
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.SelfExtOnACollectionOfOpens
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeIndependence.ComparisonEquations
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso

/-!
# Bounded above complexes with coherent cohomology on Noetherian schemes

## Main definitions

* `DCAG.Duality.minusCoh`: the objects of `D^-_Coh(𝒪_X)`.

## Main results

* `DCAG.Duality.isPseudoCoherent_of_minusCoh`: an object of `D^-_Coh` on a Noetherian scheme is
  pseudo-coherent.
* `DCAG.Duality.minusCoh_pull`: `Lg^*` preserves `D^-_Coh` for a morphism `g` of Noetherian schemes.

## References

* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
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
  have hP := RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback
    g.toLRSHom.toShHom _
    (isPseudoCoherent_of_minusCoh E hE)
  have hQ := DCAG.Cohomology.ProjectionFormulaQCohCoproducts.isDQCoh_derivedPullback_obj g E
    ((TwistedInverseImageDuality.qcoh_iff_isDQCoh E).1
      (TwistedInverseImageDuality.qcoh_of_isCoherent E hE.2))
  exact (isPseudoCoherent_iff_boundedAbove_coherent_homology X ⟨(pull g).obj E, hQ⟩).1 hP

end DCAG.Duality

end
