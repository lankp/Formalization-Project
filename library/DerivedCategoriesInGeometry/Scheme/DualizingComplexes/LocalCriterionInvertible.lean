/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalCriterionInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible

/-!
# Dualizing complexes over Gorenstein local rings

Let `K` be a dualizing complex over a Noetherian ring `A` and `p` a prime ideal. Then `A_p` is
Gorenstein if and only if `K_p` is invertible for the derived tensor product.

## Main definitions

* `Dualizing.derivedCategoryMonoidal`: the derived tensor product of modules in a larger universe.

## Main results

* `Dualizing.exists_iso_single_of_isLocallyShiftedUnit`: over a local ring a complex that is locally
  a shift of the ring is a shift of the ring.
* `Dualizing.isGorensteinLocalRing_iff_isInvertible`: the criterion for a local ring.
* `Dualizing.isGorensteinLocalRing_iff_isInvertible_localization`: the criterion at a prime ideal.

## Implementation notes

The derived tensor product is defined for modules in the universe of the ring. Modules over `R` in a
larger universe are modules over `ULift R`.

## References

* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars

universe u v w

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

/-- The values of two derived tensor products on two complexes of `R`-modules are isomorphic. -/
def derivedTensorGeneralObjIso {R : Type u} [CommRing R]
    (T T' : CochainComplex.DerivedTensor.DerivedTensorProductGeneral.{u, v} R)
    (X Y : DerivedCategory (ModuleCat.{max u v} R)) :
    (T.tensor.obj X).obj Y ≅ (T'.tensor.obj X).obj Y := by
  let rX := CochainComplex.KFlat.chosenResolution.{u, v} (DerivedCategory.Q.objPreimage X)
  let rY := CochainComplex.KFlat.chosenResolution.{u, v} (DerivedCategory.Q.objPreimage Y)
  haveI := rX.quasiIso
  haveI := rY.quasiIso
  let eX : DerivedCategory.Q.obj rX.complex ≅ X :=
    asIso (DerivedCategory.Q.map rX.π) ≪≫ DerivedCategory.Q.objObjPreimageIso X
  let eY : DerivedCategory.Q.obj rY.complex ≅ Y :=
    asIso (DerivedCategory.Q.map rY.π) ≪≫ DerivedCategory.Q.objObjPreimageIso Y
  let e (S : CochainComplex.DerivedTensor.DerivedTensorProductGeneral.{u, v} R) :
      (S.tensor.obj X).obj Y ≅
        DerivedCategory.Q.obj (CochainComplex.DerivedTensor.tensorComplex rX.complex rY.complex) :=
    (S.tensor.mapIso eX.symm).app Y ≪≫ (S.tensor.obj _).mapIso eY.symm ≪≫
      S.comparison rX.complex rY.complex rX.kFlat rY.kFlat
  exact e T ≪≫ (e T').symm

/-- The derived tensor product on the modules over `R` in a larger universe, transported from the
one over `ULift R`. -/
@[instance_reducible]
def derivedCategoryMonoidal (R : Type u) [CommRing R] :
    MonoidalCategory (DerivedCategory (ModuleCat.{max u v} R)) :=
  letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (ULift.{v} R)).choose
  Monoidal.transport
    (DCAG.TorAmplitude.scalarLift.{u, v} (R := R)).mapDerivedCategory.asEquivalence.symm

/-- A complex over `R` is invertible if and only if it is invertible over `ULift R`. -/
theorem isInvertible_iff_scalarLift (R : Type u) [CommRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R)) :
    letI := derivedCategoryMonoidal.{u, v} R
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (ULift.{v} R)).choose
    IsInvertible K ↔ IsInvertible
      ((DCAG.TorAmplitude.scalarLift.{u, v} (R := R)).mapDerivedCategory.obj K) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (ULift.{v} R)).choose
  let e := (DCAG.TorAmplitude.scalarLift.{u, v} (R := R)).mapDerivedCategory.asEquivalence
  let := derivedCategoryMonoidal.{u, v} R
  constructor
  · rintro ⟨h⟩
    refine ⟨⟨e.functor.obj h.inv, ?_, ?_⟩⟩
    · exact (e.counitIso.app _).symm ≪≫ e.functor.mapIso h.isoLeft ≪≫ e.counitIso.app _
    · exact (e.counitIso.app _).symm ≪≫ e.functor.mapIso h.isoRight ≪≫ e.counitIso.app _
  · rintro ⟨h⟩
    refine ⟨⟨e.inverse.obj h.inv, ?_, ?_⟩⟩
    · exact e.inverse.mapIso (tensorIso (Iso.refl _) (e.counitIso.app _) ≪≫ h.isoLeft)
    · exact e.inverse.mapIso (tensorIso (e.counitIso.app _) (Iso.refl _) ≪≫ h.isoRight)

/-- Derived extension of scalars from `R` to `ULift R` is the equivalence between their derived
categories. -/
def scalarLiftDerivedIso (R : Type u) [CommRing R] :
    (totalDerivedExtensionScalars.{u, max u v, max u v}
      (ULift.ringEquiv.symm : R ≃+* ULift.{v} R).toRingHom).functor ≅
      (DCAG.TorAmplitude.scalarLift.{u, v} (R := R)).mapDerivedCategory := by
  let e := (ULift.ringEquiv : ULift.{v} R ≃+* R)
  let F := ModuleCat.extendScalars.{u, max u v, max u v} e.symm.toRingHom
  let i : F ≅ DCAG.TorAmplitude.scalarLift.{u, v} (R := R) :=
    (ModuleCat.extendRestrictScalarsAdj.{max u v} e.symm.toRingHom).leftAdjointUniq
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max u v} e).toAdjunction
  letI : F.IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact totalDerivedExtensionScalarsIsoExtendScalars.{u, max u v, max u v} e.symm.toRingHom ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso F _ i

/-- Over a local ring a complex that is locally a shift of the ring is a shift of the ring. -/
theorem exists_iso_single_of_isLocallyShiftedUnit {A : Type u} [CommRing A] [IsLocalRing A]
    (L : DerivedCategory (ModuleCat.{u} A))
    (hL : DerivedCategory.Invertible.IsLocallyShiftedUnit L) :
    ∃ n : ℤ, Nonempty (L ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj (ModuleCat.of A A)) := by
  obtain ⟨g, hg, n, ⟨e⟩⟩ :=
    hL (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  let φ := algebraMap A (Localization.Away g)
  let ε : A ≃+* Localization.Away g := RingEquiv.ofBijective φ
    (IsLocalization.atUnit A _ g (IsLocalRing.notMem_maximalIdeal.mp hg)).bijective
  have : (ModuleCat.restrictScalars.{u} φ).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv ε
  have : (ModuleCat.extendScalars.{u, u, u} φ).IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj φ).isEquivalence_left_of_isEquivalence_right
  have := DCAG.Injectives.mapDerivedCategory_isEquivalence (ModuleCat.extendScalars.{u, u, u} φ)
  exact ⟨n, ⟨(ModuleCat.extendScalars.{u, u, u} φ).mapDerivedCategory.preimageIso
    ((totalDerivedExtensionScalarsIsoExtendScalars.{u, u, u} φ).symm.app L ≪≫ e ≪≫
      (extendScalarsMapDerivedCategorySingleIso φ n).symm)⟩⟩

/-- A dualizing complex over a Gorenstein local ring is invertible. -/
private theorem isInvertible_of_isGorensteinLocalRing
    (B : Type u) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (K : DerivedCategory (ModuleCat.{u} B)) (hK : IsDualizingComplex K)
    (hB : IsGorensteinLocalRing B) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    MonoidalCategory.IsInvertible K := by
  obtain ⟨T, _, -, L, -, ⟨e⟩⟩ :=
    IsDualizingComplex.exists_iso_derivedTensorProduct_invertible.{u, u} hK hB
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  obtain ⟨S, eT, -⟩ :=
    (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose_spec
  let := S
  let i : 𝟙_ (DerivedCategory (ModuleCat.{u} B)) ≅ K ⊗ L :=
    CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj B ≪≫ e ≪≫
      derivedTensorGeneralObjIso T
        (CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct
          B).tensorProduct.toGeneral K L ≪≫
      ((eT.app K).app L).symm
  exact ⟨⟨L, i.symm, β_ L K ≪≫ i.symm⟩⟩

/-- Let `K` be a dualizing complex over a Noetherian local ring `B`. Then `B` is Gorenstein if and
only if `K` is invertible. -/
theorem isGorensteinLocalRing_iff_isInvertible
    (B : Type u) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (K : DerivedCategory (ModuleCat.{u} B)) (hK : IsDualizingComplex K) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    IsGorensteinLocalRing B ↔ MonoidalCategory.IsInvertible K := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  refine ⟨isInvertible_of_isGorensteinLocalRing B K hK, fun h ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_single_of_isLocallyShiftedUnit K
    ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit K).1.mp h)
  exact isDualizingComplex_of_iso
    (((DerivedCategory.singleFunctors (ModuleCat.{u} B)).shiftIso n 0 n (by lia)).app _)
    (isDualizingComplex_shift _ (isDualizingComplex_of_iso e hK) n)

/-- The derived extension of scalars of a dualizing complex along a ring isomorphism is a
dualizing complex. -/
theorem isDualizingComplex_derivedExtensionScalars_ringEquiv
    {R : Type u} {S : Type w} [CommRing R] [CommRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (e : R ≃+* S) (K : DerivedCategory (ModuleCat.{v} R))
    (hK : IsDualizingComplex K) :
    IsDualizingComplex
      ((DCAG.PseudoCoherence.derivedExtensionScalars e.toRingHom).obj K) := by
  let : Algebra R S := e.toRingHom.toAlgebra
  have : IsLocalization (IsUnit.submonoid R) R := IsLocalization.self le_rfl
  have : IsLocalization (IsUnit.submonoid R) S :=
    IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ rfl))
  exact isDualizingComplex_localization (IsUnit.submonoid R) K hK

/-- A dualizing complex over `R` is a dualizing complex over `ULift R`. -/
private theorem isDualizingComplex_scalarLift
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (hK : IsDualizingComplex K) :
    letI := isNoetherianRing_of_ringEquiv R (ULift.ringEquiv.symm : R ≃+* ULift.{v} R)
    IsDualizingComplex
      ((DCAG.TorAmplitude.scalarLift.{u, v} (R := R)).mapDerivedCategory.obj K) := by
  let e := (ULift.ringEquiv.symm : R ≃+* ULift.{v} R)
  let := isNoetherianRing_of_ringEquiv R e
  exact isDualizingComplex_of_iso
    ((totalDerivedExtensionScalars.{u, max u v, max u v} e.toRingHom).functor.mapIso
      ((uliftDerivedSelfIso.{u, max u v} R).app K) ≪≫ (scalarLiftDerivedIso.{u, v} R).app K)
    (isDualizingComplex_derivedExtensionScalars_ringEquiv e K hK)

/-- Let `K` be a dualizing complex over a Noetherian ring `A` and `p` a prime ideal. Then `A_p` is
Gorenstein if and only if the localization `K_p` is invertible. -/
@[stacks 0DW9 "(1)(b)"]
theorem isGorensteinLocalRing_iff_isInvertible_localization
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A))
    (hK : IsDualizingComplex K)
    (p : Ideal A) [p.IsPrime] :
    let B := Localization.AtPrime p
    letI := derivedCategoryMonoidal.{u, v} B
    IsGorensteinLocalRing B ↔
      MonoidalCategory.IsInvertible
        ((DCAG.PseudoCoherence.derivedExtensionScalars
          (algebraMap A B)).obj K) := by
  let B := Localization.AtPrime p
  let C := ULift.{v} B
  let e : B ≃+* C := ULift.ringEquiv.symm
  let := isNoetherianRing_of_ringEquiv B e
  let : IsLocalRing C := e.isLocalRing
  let Kloc := (DCAG.PseudoCoherence.derivedExtensionScalars
    (algebraMap A B)).obj K
  exact (Iff.intro (isGorensteinLocalRing_of_ringEquiv e.symm)
      (isGorensteinLocalRing_of_ringEquiv e)).trans
    ((isGorensteinLocalRing_iff_isInvertible C _ (isDualizingComplex_scalarLift Kloc
      (isDualizingComplex_localization p.primeCompl K hK))).trans
    (isInvertible_iff_scalarLift.{u, v} B Kloc).symm)

end Dualizing

end
