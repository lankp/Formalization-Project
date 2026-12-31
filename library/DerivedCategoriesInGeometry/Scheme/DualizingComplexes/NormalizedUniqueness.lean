/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/NormalizedUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCohomologyGrowth
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
import all Preliminaries.MoreOnAlgebra.Dualizing.Complex
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible

/-!
# Uniqueness of the normalized dualizing complex

Two normalized dualizing complexes over a Noetherian local ring are isomorphic.

## Main results

* `Dualizing.exists_iso_single_of_isLocallyShiftedUnit`: over a local ring, an object of the derived
  category that is locally a shift of the ring is a shift of the ring.
* `Dualizing.IsNormalizedDualizingComplex.nonempty_iso`: two normalized dualizing complexes over a
  Noetherian local ring are isomorphic.

## References

* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
* [Stacks Project, Tag 0A7M](https://stacks.math.columbia.edu/tag/0A7M)
* [Stacks Project, Tag 0A83](https://stacks.math.columbia.edu/tag/0A83)
* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A normalized dualizing complex over a Noetherian local ring is unique up to isomorphism
([Stacks, Tag 0A83]). -/
@[stacks 0A83 "uniqueness of the normalized dualizing complex, modules in the universe of `A`"]
theorem IsNormalizedDualizingComplex.nonempty_iso
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {ω ω' : DerivedCategory (ModuleCat.{u} A)}
    (hω : IsNormalizedDualizingComplex.{u, u} ω)
    (hω' : IsNormalizedDualizingComplex.{u, u} ω') :
    Nonempty (ω ≅ ω') := by
  obtain ⟨L, hL, ⟨eTensor⟩⟩ := exists_isLocallyShiftedUnit_iso_derivedTensor hω.1 hω'.1
  obtain ⟨n, ⟨eL⟩⟩ := exists_iso_single_of_isLocallyShiftedUnit L hL
  let eShift : ω' ≅ ω⟦-n⟧ :=
    eTensor ≪≫ ((canonicalDerivedTensorProductFunctor A).obj ω).mapIso eL ≪≫
      derivedTensorSingleIso (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct A) ω n
  let ezero : ω⟦(-0 : ℤ)⟧ ≅ ω := by
    rw [neg_zero]
    exact (shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app ω
  have hzero : IsNormalizedDualizingComplex.{u, u} (ω⟦(-0 : ℤ)⟧) :=
    (isNormalizedDualizingComplex_congr.{u, u} ezero).mpr hω
  have hn : IsNormalizedDualizingComplex.{u, u} (ω⟦-n⟧) :=
    (isNormalizedDualizingComplex_congr.{u, u} eShift).mp hω'
  obtain rfl : n = 0 :=
    (isNormalizedDualizingComplex_shift_iff_eq.{u, u} ω 0 hzero n).mp hn
  exact ⟨(eShift ≪≫ ezero).symm⟩

/-- **Scalars exhaust the endomorphisms of a dualizing complex.** For a dualizing complex `ω` the
structure map `A → End_{D(A)}(ω)` is bijective: on a bounded injective representative `I` of `ω`
the homothety `A[0] ⟶ Hom^•(I, I)` is a quasi-isomorphism, so the degree-zero cohomology of the
endomorphism complex is free of rank one over `A`, and that cohomology is `End_{D(A)}(I)`. -/
public theorem IsDualizingComplex.bijective_algebraMap_end
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {ω : DerivedCategory (ModuleCat.{u} A)} (hω : IsDualizingComplex ω) :
    Function.Bijective (algebraMap A (End ω)) := by
  obtain ⟨a, b, I, hIGE, hILE, hIinj, ⟨eI⟩⟩ := hω.finiteInjectiveDimension
  have := hIGE
  have := hILE
  have : ∀ i : ℤ, Injective (I.X i) := hIinj
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  obtain ⟨eB⟩ := linearEquiv_homology_homComplexR_of_quasiIso_homothety I
    (hω.homothetyQuasiIso I ⟨eI.symm⟩ hIinj ⟨a, b, hIGE, hILE⟩)
  exact bijective_algebraMap_end_of_linearEquiv ω
    (((endLinearEquivOfIso.{u, u} eI).trans
      ((homologyZeroEndLinearEquiv I).symm.trans eB)).symm)

end Dualizing
