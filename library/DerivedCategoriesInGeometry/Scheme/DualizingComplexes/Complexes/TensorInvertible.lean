/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Complexes/TensorInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible

/-!
# Dualizing complexes and invertible objects

Let `A` be a Noetherian ring. The derived tensor product of a dualizing complex with an invertible
object of `D(A)` is a dualizing complex.

## Main results

* `Dualizing.isDualizingComplex_derivedTensor_of_isLocallyShiftedUnit`: the statement for an object
  that is, near every prime, a shift of the ring.
* `Dualizing.isDualizingComplex_tensor_of_isInvertible`: the statement for an invertible object.

## References

* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
* [Stacks Project, Tag 0A7H](https://stacks.math.columbia.edu/tag/0A7H)
* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

/-- The derived tensor product of `Y` with the ring in degree `n` is `Y⟦-n⟧`. -/
private def derivedTensorSingleIso {R : Type u} [CommRing R] (T : DerivedTensorProduct R)
    (Y : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    (T.tensor.obj Y).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) ≅ Y⟦-n⟧ :=
  (T.tensor.obj Y).mapIso (((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso
      (-n) n 0 (by lia)).app (ModuleCat.of R R)).symm ≪≫
    ((T.tensor.obj Y).commShiftIso (-n)).app
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≪≫
    (shiftFunctor _ (-n)).mapIso (T.rightUnitor.app Y)

/-- If the derived tensor products of `L` and `Linv` in both orders are the ring in degree zero,
then `L` is invertible in `D(R)`. -/
private theorem isInvertible_of_derivedTensor_iso_single (R : Type u) [CommRing R]
    (L Linv : DerivedCategory (ModuleCat.{u} R))
    (h₁ : Nonempty (((canonicalDerivedTensorProductFunctor R).obj L).obj Linv ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))
    (h₂ : Nonempty (((canonicalDerivedTensorProductFunctor R).obj Linv).obj L ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
    MonoidalCategory.IsInvertible L := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
  let e := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    R).choose_spec.choose_spec.choose
  exact ⟨{ inv := Linv
           isoLeft := (e.app L).app Linv ≪≫ h₁.some ≪≫ (monoidalUnitIsoSingleFunctorObj R).symm
           isoRight := (e.app Linv).app L ≪≫ h₂.some ≪≫ (monoidalUnitIsoSingleFunctorObj R).symm }⟩

/-- Let `X` be a dualizing complex of a Noetherian ring and `L` an object that is, near every prime,
a shift of the ring. Then `X ⊗ᴸ L` is a dualizing complex. -/
public theorem isDualizingComplex_derivedTensor_of_isLocallyShiftedUnit
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (X L : DerivedCategory (ModuleCat.{u} A)) (hX : IsDualizingComplex X)
    (hL : DerivedCategory.Invertible.IsLocallyShiftedUnit L) :
    IsDualizingComplex (((canonicalDerivedTensorProductFunctor A).obj X).obj L) := by
  let P : A → Prop := fun f ↦ ∃ n : ℤ,
    Nonempty ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap A (Localization.Away f))).functor.obj L ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
        (ModuleCat.of (Localization.Away f) (Localization.Away f)))
  have hspan : Ideal.span (Set.range (Subtype.val : {f : A // P f} → A)) = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hfL⟩ := hL p hp.isPrime
    exact hf (hle (Ideal.subset_span ⟨⟨f, hfL⟩, rfl⟩))
  refine isDualizingComplex_of_localizations (Subtype.val : {f : A // P f} → A) _ hspan ?_
  rintro ⟨f, n, ⟨eL⟩⟩
  let Rf := Localization.Away f
  let D := totalDerivedExtensionScalars.{u, u, u} (algebraMap A Rf)
  refine isDualizingComplex_of_iso ?_ (isDualizingComplex_shift _ (isDualizingComplex_of_iso
    ((DerivedCategory.Invertible.localizationAwayIso.{u, u} f).app X).symm
    (isDualizingComplex_localizationAway f X hX)) (-n))
  exact (derivedTensorSingleIso (canonicalDerivedTensorProduct Rf) (D.functor.obj X) n).symm ≪≫
    ((canonicalDerivedTensorProductFunctor Rf).obj (D.functor.obj X)).mapIso eL.symm ≪≫
    RingTheory.TorProducts.derivedTensorBaseChangeIso (algebraMap A Rf) D X L ≪≫
    (DerivedCategory.Invertible.localizationAwayIso.{u, u} f).app _

/-- The derived tensor product of a dualizing complex of a Noetherian ring with an invertible object
is a dualizing complex. -/
public theorem isDualizingComplex_tensor_of_isInvertible
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X L : DerivedCategory (ModuleCat.{u} A)} (hX : IsDualizingComplex X)
    (hL : letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
      MonoidalCategory.IsInvertible L) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
    IsDualizingComplex (X ⊗ L) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
  let e := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    A).choose_spec.choose_spec.choose
  exact isDualizingComplex_of_iso ((e.app X).app L).symm
    (isDualizingComplex_derivedTensor_of_isLocallyShiftedUnit X L hX
      ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit L).1.mp hL))

/-- For two dualizing complexes `X` and `Y` of a Noetherian ring there is an object `L` that is,
near every prime, a shift of the ring, with `Y ≅ X ⊗ᴸ L` ([Stacks, Tag 0A7F]). -/
private theorem exists_isLocallyShiftedUnit_iso_derivedTensor
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X Y : DerivedCategory (ModuleCat.{u} A)}
    (hX : IsDualizingComplex X) (hY : IsDualizingComplex Y) :
    ∃ L : DerivedCategory (ModuleCat.{u} A),
      DerivedCategory.Invertible.IsLocallyShiftedUnit L ∧
        Nonempty (Y ≅ ((canonicalDerivedTensorProductFunctor A).obj X).obj L) := by
  obtain ⟨T, m, ⟨⟨eT⟩, ⟨eU⟩⟩, L, hL, ⟨eY⟩⟩ :=
    IsDualizingComplex.exists_iso_derivedTensorProduct_invertible.{u, u} hX hY
  let g := derivedTensorGeneralObjIso.{u, u} T (canonicalDerivedTensorProduct A).toGeneral
  obtain ⟨Linv, h₁, h₂⟩ : ∃ Linv : DerivedCategory (ModuleCat.{u} A),
      Nonempty (((canonicalDerivedTensorProductFunctor A).obj L).obj Linv ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ∧
      Nonempty (((canonicalDerivedTensorProductFunctor A).obj Linv).obj L ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
    let := m
    obtain ⟨d⟩ := hL
    let eUA : 𝟙_ (DerivedCategory (ModuleCat.{u} A)) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
      eU ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso
        (ULift.moduleEquiv : ULift.{u} A ≃ₗ[A] A).toModuleIso
    exact ⟨d.inv,
      ⟨(g L d.inv).symm ≪≫ ((eT.app L).app d.inv).symm ≪≫ d.isoLeft ≪≫ eUA⟩,
      ⟨(g d.inv L).symm ≪≫ ((eT.app d.inv).app L).symm ≪≫ d.isoRight ≪≫ eUA⟩⟩
  refine ⟨L, ?_, ⟨eY ≪≫ g X L⟩⟩
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
  exact (DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit L).1.mp
    (isInvertible_of_derivedTensor_iso_single A L Linv h₁ h₂)

end Dualizing

end
