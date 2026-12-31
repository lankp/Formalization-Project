/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible

/-!
# Dualizing complexes over Gorenstein rings are invertible

Let `K` be a dualizing complex over a Noetherian ring `A`. Then `A` is Gorenstein if and only if `K`
is invertible for the derived tensor product.

## Main results

* `Dualizing.isGorensteinRing_iff_isInvertible_canonical`: the criterion.

## References

* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
* [Stacks Project, Tag 0FNQ](https://stacks.math.columbia.edu/tag/0FNQ)
* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- A dualizing complex over a Noetherian Gorenstein ring is invertible. -/
theorem isInvertible_of_isGorensteinRing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : Dualizing.IsDualizingComplex K) (hG : Dualizing.IsGorensteinRing A) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
    MonoidalCategory.IsInvertible K := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
  apply (DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit K).1.mpr
  intro p hp
  obtain ⟨f, hfp, n, he⟩ :=
      IsDualizingComplex.exists_isLocalized_iso_shift_single K hK p (hG p)
  let Rf := Localization.Away f
  let Uout := ModuleCat.uliftFunctor.{u} Rf
  let D := totalDerivedExtensionScalars.{u, u, u} (algebraMap A Rf)
  let eD : D.functor.obj ((ModuleCat.uliftFunctor.{u} A).mapDerivedCategory.obj K) ≅
      D.functor.obj K :=
    D.functor.mapIso ((uliftDerivedSelfIso A).app K)
  let eShift :
        ((DerivedCategory.singleFunctor (ModuleCat.{u} Rf) 0).obj
          (Uout.obj (ModuleCat.of Rf Rf)))⟦-n⟧ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} Rf) n).obj (ModuleCat.of Rf Rf) :=
    ((DerivedCategory.singleFunctors (ModuleCat.{u} Rf)).shiftIso (-n) n 0 (by lia)).app
          (Uout.obj (ModuleCat.of Rf Rf)) ≪≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} Rf) n).mapIso
        (ULift.moduleEquiv : ULift.{u} Rf ≃ₗ[Rf] Rf).toModuleIso
  exact ⟨f, hfp, n, ⟨eD.symm ≪≫ he.some ≪≫ eShift⟩⟩

/-- A Noetherian ring with an invertible dualizing complex is Gorenstein. -/
theorem isGorensteinRing_of_isInvertible
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : Dualizing.IsDualizingComplex K) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
    MonoidalCategory.IsInvertible K → Dualizing.IsGorensteinRing A := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
  intro hInv p hp
  let B := Localization.AtPrime p
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  let Kloc := (DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K
  have hKloc : MonoidalCategory.IsInvertible Kloc :=
    DerivedCategory.Invertible.isInvertible_derivedExtensionScalars (algebraMap A B)
      ((ModuleCat.uliftFunctor.{u} A).mapDerivedCategory.obj K)
      (isInvertible_of_iso ((uliftDerivedSelfIso A).app K).symm hInv)
  have hLift :
      let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
        (ULift.{u} B)).choose
      MonoidalCategory.IsInvertible
        ((DCAG.TorAmplitude.scalarLift.{u, u} (R := B)).mapDerivedCategory.obj
          Kloc) := by
    let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (ULift.{u} B)).choose
    exact isInvertible_of_iso
      ((scalarLiftDerivedIso.{u, u} B).app Kloc)
      (DerivedCategory.Invertible.isInvertible_derivedExtensionScalars
        (ULift.ringEquiv.symm : B ≃+* ULift.{u} B).toRingHom Kloc hKloc)
  exact (isGorensteinLocalRing_iff_isInvertible_localization K hK p).2
    ((isInvertible_iff_scalarLift.{u, u} B Kloc).mpr hLift)

/-- Let `K` be a dualizing complex over a Noetherian ring `A`. Then `A` is Gorenstein if and only if
`K` is invertible. -/
@[stacks 0DW9 "(1)(a)"]
theorem isGorensteinRing_iff_isInvertible_canonical
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : Dualizing.IsDualizingComplex K) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
    Dualizing.IsGorensteinRing A ↔ MonoidalCategory.IsInvertible K :=
  ⟨isInvertible_of_isGorensteinRing K hK, isGorensteinRing_of_isInvertible K hK⟩

end Dualizing

end
