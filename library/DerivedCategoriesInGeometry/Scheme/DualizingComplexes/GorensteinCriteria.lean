/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.Categories.Dualizing.InvertibleTransport
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationAwayDualizing
public import Mathlib.RingTheory.Localization.Away.Basic
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible

/-!
# A global criterion for Gorenstein rings

Let `A` be a Noetherian ring admitting a dualizing complex `K`. Then `A` is Gorenstein exactly
when `K` is an invertible object of `D(A)` for the derived tensor product.

## Main results

* `Dualizing.isGorensteinRing_iff_isInvertible_canonical` — the same criterion read at the
  canonical derived tensor product, which exists when the two universes agree.

## Implementation notes

Both directions are checked prime by prime, against the local criterion
`Dualizing.isGorensteinLocalRing_iff_isInvertible_localization` [Stacks, Tag 0DW9 (1)(b)] and the
Zariski-local description of invertibility
`DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit` [Stacks, Tag 0FNT]. The two are
not stated over the same neighbourhoods: invertibility is a condition on principal localizations,
while Gorensteinness constrains the complex only after localizing at a prime. Passing from the
second to the first is `Dualizing.IsDualizingComplex.exists_isLocalized_iso_shift_single`, which
spreads a trivialization at a prime out to a principal neighbourhood of it. In the other direction
invertibility is carried along derived extension of scalars, after the coefficient equivalence of
`Dualizing.isInvertible_iff_scalarLift` has moved it into the universe the localized complex lives
in.

The monoidal structure is the canonical derived tensor product of [Stacks, Tag 0FNQ], which is
extracted from `DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory` rather than
found by instance search: a derived category carries no ambient monoidal structure.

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

/-- A dualizing complex over a Noetherian Gorenstein ring is invertible for the canonical derived
tensor product. -/
theorem isInvertible_of_isGorensteinRing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : Dualizing.IsDualizingComplex K) (hG : Dualizing.IsGorensteinRing A) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
    MonoidalCategory.IsInvertible K := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
  apply (DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit K).1.mpr
  change ∀ p : Ideal A, p.IsPrime →
      ∃ f : A, f ∉ p ∧ ∃ n : ℤ,
        Nonempty
          (((totalDerivedExtensionScalars.{u, u, u}
              (algebraMap A (Localization.Away f))).functor.obj K) ≅
            ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
              (ModuleCat.of (Localization.Away f) (Localization.Away f))))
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
    ((DerivedCategory.singleFunctors (ModuleCat.{u} Rf)).shiftIso (-n) n 0 (by omega)).app
          (Uout.obj (ModuleCat.of Rf Rf)) ≪≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} Rf) n).mapIso
        (ULift.moduleEquiv : ULift.{u} Rf ≃ₗ[Rf] Rf).toModuleIso
  exact ⟨f, hfp, n, ⟨eD.symm ≪≫ he.some ≪≫ eShift⟩⟩

/-- A Noetherian ring with a dualizing complex that is invertible for the canonical derived
tensor product is Gorenstein. -/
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

/-- **Stacks Project, Tag 0DW9 (1)(a).** A Noetherian ring with a dualizing complex is
Gorenstein exactly when that complex is invertible, for the canonical derived tensor product
of [Stacks, Tag 0FNQ], which is available when the module universe is the ring's own. -/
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
