/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UbiquityCompleteLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.CommutativeAlgebra.KrullDimension.GoingUpGoingDown
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedFiniteMap
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RegularLocalNormalizedShift
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing

/-!
# Dualizing complexes over complete local rings

A Noetherian complete local ring is a quotient of a power series ring over a field or a Cohen ring,
hence of a regular local ring. So it has a normalized dualizing complex.

## Main results

* `Dualizing.exists_isNormalizedDualizingComplex_of_isPrecomplete_maximalIdeal`: a normalized
  dualizing complex exists.
* `Dualizing.exists_isDualizingComplex_of_isPrecomplete_maximalIdeal`: a dualizing complex exists.

## Implementation notes

A Noetherian local ring is separated for the maximal ideal, so completeness is precompleteness.

## References

* [Stacks Project, Tag 0BFR](https://stacks.math.columbia.edu/tag/0BFR)
* [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A)
* [Stacks Project, Tag 0AX1](https://stacks.math.columbia.edu/tag/0AX1)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A Noetherian complete local ring has a normalized dualizing complex. -/
theorem exists_isNormalizedDualizingComplex_of_isPrecomplete_maximalIdeal
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsPrecomplete (IsLocalRing.maximalIdeal A) A] :
    ∃ ω : DerivedCategory (ModuleCat.{u} A), IsNormalizedDualizingComplex.{u, 0} ω := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A := IsAdicComplete.mk
  obtain ⟨n, Λ, _, _, hΛ, f, hf⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries A).2
      (Ideal.fg_of_isNoetherianRing _)
  have : IsRegularLocalRing Λ := by
    rcases hΛ with hΛ | hΛ
    · let : Field Λ := hΛ.toField
      infer_instance
    · have : IsCohenRing Λ := hΛ
      infer_instance
  have : IsRegularLocalRing (MvPowerSeries (Fin n) Λ) := MvPowerSeries.isRegularLocalRing Λ n
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  obtain ⟨d, -, hd⟩ :=
    exists_ringKrullDim_eq_and_isNormalizedDualizingComplex_single_self_shift
      (MvPowerSeries (Fin n) Λ)
  exact ⟨_, isNormalizedDualizingComplex_derivedHom.{u, 0} f
    (RingHom.Finite.of_surjective f hf) _ hd⟩

/-- A Noetherian complete local ring has a dualizing complex. -/
@[stacks 0BFR "Noetherian complete local rings"]
theorem exists_isDualizingComplex_of_isPrecomplete_maximalIdeal
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsPrecomplete (IsLocalRing.maximalIdeal A) A] :
    ∃ K : DerivedCategory (ModuleCat.{u} A), IsDualizingComplex K := by
  obtain ⟨ω, hω⟩ := exists_isNormalizedDualizingComplex_of_isPrecomplete_maximalIdeal A
  exact ⟨ω, hω.1⟩

end Dualizing

end
