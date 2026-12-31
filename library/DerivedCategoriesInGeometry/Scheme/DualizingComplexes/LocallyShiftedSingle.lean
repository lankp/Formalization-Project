/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocallyShiftedSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree

/-!
# Dualizing complexes near a Gorenstein point

Let `K` be a dualizing complex over a Noetherian ring `A` and `p` a prime ideal such that `A_p` is
Gorenstein. Then there is `f ∉ p` such that `K_f` is the ring `A_f` in one degree.

## Main definitions

* `Dualizing.localizedHomologyIso`: cohomology commutes with localization.

## Main results

* `Dualizing.IsDualizingComplex.exists_isLocalized_iso_shift_single`: near a Gorenstein point a
  dualizing complex is a shift of the ring.

## References

* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Let `K` be a dualizing complex and `A_p` a Gorenstein local ring. Then the localization `K_p` is
the ring `A_p` in one degree. -/
private theorem exists_localization_iso_single
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K)
    (p : Ideal A) [p.IsPrime] (hp : IsGorensteinLocalRing (Localization.AtPrime p)) :
    ∃ n : ℤ, Nonempty
      ((DCAG.PseudoCoherence.derivedExtensionScalars
          (algebraMap A (Localization.AtPrime p))).obj K ≅
        (DerivedCategory.singleFunctor (ModuleCat.{max u v} (Localization.AtPrime p)) n).obj
          ((ModuleCat.uliftFunctor.{v} (Localization.AtPrime p)).obj
            (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)))) := by
  let B := Localization.AtPrime p
  let F := DCAG.TorAmplitude.scalarLift.{u, v} (R := B)
  let := derivedCategoryMonoidal.{u, v} B
  have : IsLocalRing (ULift.{v} B) := (ULift.ringEquiv.symm : B ≃+* ULift.{v} B).isLocalRing
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_single_of_isLocallyShiftedUnit _
    ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit _).1.mp
      ((isInvertible_iff_scalarLift.{u, v} B _).mp
        ((isGorensteinLocalRing_iff_isInvertible_localization K hK p).mp hp)))
  exact ⟨n, ⟨F.mapDerivedCategory.preimageIso
    (e ≪≫ ((F.mapDerivedCategorySingleFunctor n).app
      ((ModuleCat.uliftFunctor.{v} B).obj (ModuleCat.of B B))).symm)⟩⟩

/-- The localization of the cohomology of `K` at `S` is the cohomology of the derived extension of
scalars of `K` to the localization of `A` at `S`. -/
noncomputable def localizedHomologyIso
    {A : Type u} [CommRing A] (S : Submonoid A) (B : Type u) [CommRing B] [Algebra A B]
    [IsLocalization S B] (K : DerivedCategory (ModuleCat.{v} A)) (n : ℤ) :
    ModuleCat.of A (LocalizedModule S
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K)) ≅
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} B) n).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K)) :=
  let U := ModuleCat.uliftFunctor.{u, v} A
  ((CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso
      (R := A) (A := B) S n).app (U.mapDerivedCategory.obj K) ≪≫
    (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, max v u} S).mapIso
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso U n).app K) ≪≫
    localizedModuleUliftIso (R := A) S).symm

/-- The isomorphism `localizedHomologyIso` for the localization away from `f` is linear over
`A_f`. -/
private noncomputable def localizedHomologyAwayLinearEquiv
    {A : Type u} [CommRing A] (f : A) (K : DerivedCategory (ModuleCat.{v} A)) (n : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) n).obj
      ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap A (Localization.Away f))).obj K)) ≃ₗ[Localization.Away f]
      LocalizedModule.Away f
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K) := by
  let B := Localization.Away f
  let N := (ModuleCat.restrictScalars (algebraMap A B)).obj
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} B) n).obj
      ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K))
  let e : ↑N ≃ₗ[A] LocalizedModule.Away f
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K) :=
    (localizedHomologyIso (.powers f) B K n).symm.toLinearEquiv
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact e.extendScalarsOfIsLocalization (Submonoid.powers f) B

/-- The localization of `ULift A` away from `f` is `ULift A_f`. -/
private noncomputable def localizedAwayRegularIso {A : Type u} [CommRing A] (f : A) :
    LocalizedModule.Away f (ULift.{v} A) ≃ₗ[Localization.Away f]
      ULift.{v} (Localization.Away f) := by
  let B := Localization.Away f
  let g : ULift.{v} A →ₗ[A] ULift.{v} B :=
    (ULift.moduleEquiv.symm : B ≃ₗ[A] ULift.{v} B).toLinearMap.comp
      ((Algebra.linearMap A B).comp (ULift.moduleEquiv : ULift.{v} A ≃ₗ[A] A).toLinearMap)
  have hg : IsLocalizedModule (Submonoid.powers f) g := inferInstance
  exact (IsLocalizedModule.linearEquiv (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) (ULift.{v} A))
      g).extendScalarsOfIsLocalization (Submonoid.powers f) B

/-- Let `M` and `N` be finitely presented modules and `M_p ≃ N_p` an isomorphism. Then there are a
homomorphism `M ⟶ N` and `r ∉ p` such that the homomorphism is bijective after localization away
from every multiple of `r`. -/
private theorem exists_linearMap_bijective_of_localizedEquiv {A : Type*} [CommRing A]
    (p : Ideal A) [p.IsPrime] {M N N' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    [Module.FinitePresentation A M] [Module.FinitePresentation A N]
    (g : N →ₗ[A] N') [IsLocalizedModule p.primeCompl g]
    (e : LocalizedModule p.primeCompl M ≃ₗ[A] N') :
    ∃ r ∉ p, ∃ φ : M →ₗ[A] N,
      ∀ t : A, r ∣ t → Function.Bijective (LocalizedModule.map (.powers t) φ) := by
  let f := LocalizedModule.mkLinearMap p.primeCompl M
  obtain ⟨φ, s, hφ⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (S := p.primeCompl) (f := g) (g := e.toLinearMap.comp f)
  have hmap : IsLocalizedModule.map p.primeCompl f g φ = s • e.toLinearMap := by
    apply IsLocalizedModule.linearMap_ext p.primeCompl f g
    rw [IsLocalizedModule.map_comp]
    simpa [LinearMap.smul_comp] using hφ
  obtain ⟨r, hr, h⟩ := exists_bijective_map_powers p.primeCompl f g φ (by
    rw [hmap]
    exact ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g s)).comp e.bijective)
  exact ⟨r, hr, φ, h⟩

/-- Let the cohomology module `M` of `K` in degree `n` be finite with `M_p` free of rank one. Then
there are a homomorphism `M ⟶ A` and `r ∉ p` such that the homomorphism is bijective after
localization away from every multiple of `r`. -/
private theorem exists_homology_map_bijective
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (K : DerivedCategory (ModuleCat.{v} A)) (n : ℤ)
    [Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K)]
    (e : (DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.AtPrime p)) n).obj
        ((DCAG.PseudoCoherence.derivedExtensionScalars
          (algebraMap A (Localization.AtPrime p))).obj K) ≅
        (ModuleCat.uliftFunctor.{v} (Localization.AtPrime p)).obj
          (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p))) :
    ∃ r ∉ p, ∃ φ : ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K) →ₗ[A]
        ULift.{v} A,
      ∀ t : A, r ∣ t → Function.Bijective (LocalizedModule.map (.powers t) φ) := by
  let B := Localization.AtPrime p
  let N := (ModuleCat.restrictScalars (algebraMap A B)).obj
    ((ModuleCat.uliftFunctor.{v} B).obj (ModuleCat.of B B))
  have : Module.FinitePresentation A
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K) :=
    Module.finitePresentation_of_finite A _
  have : Module.FinitePresentation A (ULift.{v} A) := Module.finitePresentation_of_finite A _
  let ε : ↑N ≃ₗ[A] B :=
    { toFun := ULift.down
      invFun := ULift.up
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ (Algebra.smul_def a x.down).symm }
  let g : ULift.{v} A →ₗ[A] ↑N :=
    ε.symm.toLinearMap.comp ((Algebra.linearMap A B).comp
      (ULift.moduleEquiv : ULift.{v} A ≃ₗ[A] A).toLinearMap)
  have : IsLocalizedModule p.primeCompl g := inferInstance
  exact exists_linearMap_bijective_of_localizedEquiv p g
    (localizedHomologyIso p.primeCompl B K n ≪≫
      (ModuleCat.restrictScalars (algebraMap A B)).mapIso e).toLinearEquiv

/-- If the localization of `M` away from `r` is zero, then so is the localization away from every
multiple of `r`. -/
private theorem subsingleton_localizedModule_away_of_dvd {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {r t : A} (h : r ∣ t)
    (hr : Subsingleton (LocalizedModule.Away r M)) : Subsingleton (LocalizedModule.Away t M) := by
  obtain ⟨s, rfl⟩ := h
  refine LocalizedModule.subsingleton_iff.mpr fun m ↦ ?_
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := LocalizedModule.subsingleton_iff.mp hr m
  exact ⟨(r * s) ^ k, ⟨k, rfl⟩, by rw [mul_pow, mul_comm, mul_smul, hk, smul_zero]⟩

/-- Let `K` be a dualizing complex whose cohomology in the degrees `i ≠ n` vanishes at `p`. Then
there is `q ∉ p` such that this cohomology vanishes after localization away from every multiple of
`q`. -/
private theorem exists_subsingleton_localizedModule_homology
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K)
    (p : Ideal A) [p.IsPrime] (n : ℤ)
    (h : ∀ i ≠ n, Subsingleton (LocalizedModule p.primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K))) :
    ∃ q ∉ p, ∀ t : A, q ∣ t → ∀ i ≠ n, Subsingleton (LocalizedModule.Away t
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) := by
  obtain ⟨a, b, I, _, _, -, ⟨e⟩⟩ := hK.finiteInjectiveDimension
  have : K.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have : K.IsLE b := DerivedCategory.TStructure.t.isLE_of_iso e.symm b
  have h' (i : ℤ) (hi : i ≠ n) : ∃ r ∉ p, Subsingleton (LocalizedModule.Away r
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) :=
    have := hK.finiteCohomology i
    have := h i hi
    LocalizedModule.exists_subsingleton_away p
  choose! r hr hr' using h'
  refine ⟨∏ i ∈ (Finset.Icc a b).erase n, r i,
    p.primeCompl.prod_mem fun i hi ↦ hr i (Finset.ne_of_mem_erase hi), fun t ht i hi ↦ ?_⟩
  by_cases hab : i ∈ Finset.Icc a b
  · exact subsingleton_localizedModule_away_of_dvd
      ((Finset.dvd_prod_of_mem r (Finset.mem_erase.mpr ⟨hi, hab⟩)).trans ht) (hr' i hi)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (show IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K) by
        rcases lt_or_ge i a with hia | hia
        · exact K.isZero_of_isGE a i hia
        · exact K.isZero_of_isLE b i (not_le.mp fun hib ↦ hab (Finset.mem_Icc.mpr ⟨hia, hib⟩)))
    infer_instance

/-- Let `K` be a dualizing complex over a Noetherian ring `A` and `A_p` a Gorenstein local ring.
Then there are `f ∉ p` and `n` such that `K_f` is the ring `A_f` in degree `n`. -/
theorem IsDualizingComplex.exists_isLocalized_iso_shift_single
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A))
    (hK : Dualizing.IsDualizingComplex K) (p : Ideal A) [p.IsPrime]
    (hp : Dualizing.IsGorensteinLocalRing (Localization.AtPrime p)) :
    ∃ f ∉ p, ∃ n : ℤ,
      Nonempty
        ((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap A (Localization.Away f))).obj K ≅
          ((DerivedCategory.singleFunctor
              (ModuleCat.{max u v} (Localization.Away f)) 0).obj
            ((ModuleCat.uliftFunctor.{v} (Localization.Away f)).obj
              (ModuleCat.of (Localization.Away f) (Localization.Away f))))⟦-n⟧) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_localization_iso_single K hK p hp
  have := DerivedCategory.TStructure.t.isGE_of_iso e.symm n
  have := DerivedCategory.TStructure.t.isLE_of_iso e.symm n
  obtain ⟨q, hq, hq'⟩ := exists_subsingleton_localizedModule_homology K hK p n fun i hi ↦
    ModuleCat.isZero_iff_subsingleton.mp (((ModuleCat.restrictScalars _).map_isZero
      (hi.lt_or_gt.elim (DerivedCategory.isZero_of_isGE _ n i ·)
        (DerivedCategory.isZero_of_isLE _ n i ·))).of_iso
          (localizedHomologyIso p.primeCompl (Localization.AtPrime p) K i))
  have := hK.finiteCohomology n
  obtain ⟨r, hr, φ, hφ⟩ := exists_homology_map_bijective p K n
    ((DerivedCategory.homologyFunctor _ n).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app _)
  let f := r * q
  let B := Localization.Away f
  obtain ⟨eK⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero
    ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K) n fun i hi ↦
      have := hq' f (dvd_mul_left q r) i hi
      ModuleCat.isZero_iff_subsingleton.mpr (localizedHomologyAwayLinearEquiv f K i).subsingleton
  let eM := (localizedHomologyAwayLinearEquiv f K n).trans
    ((LinearEquiv.ofBijective _ (hφ f (dvd_mul_right r q))).trans (localizedAwayRegularIso f))
  exact ⟨f, p.primeCompl.mul_mem hr hq, n,
    ⟨eK ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{max u v} B) n).mapIso eM.toModuleIso ≪≫
      (((DerivedCategory.singleFunctors (ModuleCat.{max u v} B)).shiftIso (-n) n 0 (by lia)).app
        ((ModuleCat.uliftFunctor.{v} B).obj (ModuleCat.of B B))).symm⟩⟩

end Dualizing
