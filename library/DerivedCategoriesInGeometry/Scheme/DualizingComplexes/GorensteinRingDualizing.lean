/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinRingDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Essential
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
import all Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# Gorenstein rings with a dualizing complex

A Noetherian ring in degree zero is a dualizing complex if and only if it has finite injective
dimension. A Noetherian Gorenstein ring that has a dualizing complex is itself one.

## Main results

* `Dualizing.isDualizingComplex_single_self_iff`: the criterion by injective dimension.
* `Dualizing.exists_isDualizingComplex_iff_regularModule`: the criterion for Gorenstein rings.

## References

* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing

section InjectiveDimension

open DCAG.InjectiveDimension

/-- If the complex `M` in degree zero has finite injective dimension, then so has the module `M`. -/
@[sga "6 I 5.7" "b)"]
private theorem exists_hasInjectiveDimensionLE_of_hasFiniteInjectiveDimension_single
    {A : Type u} [CommRing A] [Small.{w} A] {M : ModuleCat.{w} A}
    (h : HasFiniteInjectiveDimension
      ((DerivedCategory.singleFunctor (ModuleCat.{w} A) 0).obj M)) :
    ∃ n : ℕ, HasInjectiveDimensionLE M n := by
  obtain ⟨a, b, I, hGE, hLE, hI, ⟨e⟩⟩ := h
  let K := (DerivedCategory.singleFunctor (ModuleCat.{w} A) 0).obj M
  have hExt := (hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing K a b).1.mp
    ⟨I, hGE, hLE, hI, ⟨e⟩⟩
  refine ⟨b.toNat, ?_⟩
  change CategoryTheory.HasInjectiveDimensionLT M (b.toNat + 1)
  rw [CategoryTheory.hasInjectiveDimensionLT_iff]
  intro i hi N x
  have : Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{w} A) 0).obj N) K (i : ℤ)) :=
    hExt N (i : ℤ) (Or.inr (by lia))
  exact (Equiv.subsingleton (CategoryTheory.Abelian.Ext.homEquiv
    (C := ModuleCat.{w} A) (X := N) (Y := M) (n := i))).elim x _

/-- If the module `M` has finite injective dimension, then so has the complex `M` in degree zero. -/
@[sga "6 I 5.7" "b)"]
private theorem hasFiniteInjectiveDimension_single_of_exists_hasInjectiveDimensionLE
    {A : Type u} [CommRing A] [Small.{u} A] {M : ModuleCat.{u} A}
    (h : ∃ n : ℕ, HasInjectiveDimensionLE M n) :
    HasFiniteInjectiveDimension
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) := by
  let K := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M
  let L := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M
  have hterms : ∀ i : ℤ, ∃ n : ℕ, HasInjectiveDimensionLE (L.X i) n := by
    intro i
    obtain rfl | hi := eq_or_ne i 0
    · exact h
    · have : CategoryTheory.HasInjectiveDimensionLT (L.X i) 0 := IsZero.hasInjectiveDimensionLT_zero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
      exact ⟨0, hasInjectiveDimensionLT_of_ge (L.X i) 0 1 (by lia)⟩
  exact (hasFiniteInjectiveDimension_of_bounded K).2 L
    ⟨((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).app M).symm⟩
    ⟨0, 0, inferInstance, inferInstance⟩ hterms

end InjectiveDimension

/-- A Noetherian ring in degree zero is a dualizing complex if and only if the ring has finite
injective dimension as a module. -/
theorem isDualizingComplex_single_self_iff (A : Type u) [CommRing A] [IsNoetherianRing A] :
    IsDualizingComplex
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ↔
      ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of A A : ModuleCat.{u} A) n :=
  ⟨fun h ↦ exists_hasInjectiveDimensionLE_of_hasFiniteInjectiveDimension_single
      h.finiteInjectiveDimension,
    fun h ↦ ⟨hasFiniteInjectiveDimension_single_of_exists_hasInjectiveDimensionLE h,
      finite_homology_ring A, isDerivedHomothetyQuasiIso_ring A⟩⟩

/-- If the module `ULift A` in degree zero is a dualizing complex, then so is `A`. -/
theorem isDualizingComplex_single_self_of_ulift
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    (h : IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{max u w} A) 0).obj
        (ModuleCat.of A (ULift.{w} A)))) :
    IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  obtain ⟨n, hn⟩ := exists_hasInjectiveDimensionLE_of_hasFiniteInjectiveDimension_single
    (M := (ModuleCat.of A (ULift.{w} A) : ModuleCat.{max u w} A)) h.finiteInjectiveDimension
  refine (isDualizingComplex_single_self_iff A).2 ⟨n, ?_⟩
  have e : (ModuleCat.of A A : ModuleCat.{u} A) ≃ₗ[A]
      (ModuleCat.of A (ULift.{w} A) : ModuleCat.{max u w} A) :=
    (ULift.moduleEquiv (R := A) (M := A)).symm
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv e n).2 hn

/-- If a Noetherian Gorenstein ring has a dualizing complex, then the ring in degree zero is a
dualizing complex. -/
private theorem isDualizingComplex_single_self_of_isGorensteinRing
    {A : Type u} [CommRing A] [IsNoetherianRing A] (hA : IsGorensteinRing A)
    {K : DerivedCategory (ModuleCat.{v} A)} (hK : IsDualizingComplex K) :
    IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  have h (p : {p : Ideal A // p.IsPrime}) :=
    have := p.2
    IsDualizingComplex.exists_isLocalized_iso_shift_single K hK p.1 (hA p.1)
  choose f hf n e using h
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra hnot
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hnot
    exact hf ⟨m, hm.isPrime⟩ (hsm (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  refine isDualizingComplex_of_localizations f _ hspan fun p ↦ ?_
  let B := Localization.Away (f p)
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.Flat.holdsForLocalizationAway B (f p))
  have hB : IsDualizingComplex ((DerivedCategory.singleFunctor (ModuleCat.{max u v} B) 0).obj
      (ModuleCat.of B (ULift.{v} B))) :=
    isDualizingComplex_of_iso
      ((shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{max u v} B)) (-n p) (n p)
        (by lia)).app _)
      (isDualizingComplex_shift _ (isDualizingComplex_of_iso (e p).some
        (isDualizingComplex_localization (Submonoid.powers (f p)) K hK)) (n p))
  exact isDualizingComplex_of_iso ((extendScalarsMapDerivedCategorySingleIso _ 0).symm ≪≫
      (extendScalarsIsoLocalizationAwayFunctorAux (f p)).app _)
    (isDualizingComplex_single_self_of_ulift B hB)

/-- A Noetherian Gorenstein ring has a dualizing complex if and only if the ring in degree zero is
a dualizing complex. -/
@[stacks 0DW9 "(2)"]
theorem exists_isDualizingComplex_iff_regularModule
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    (hA : IsGorensteinRing A) :
    (∃ K : DerivedCategory (ModuleCat.{max u v} A), IsDualizingComplex K) ↔
      IsDualizingComplex
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  refine ⟨fun ⟨K, hK⟩ ↦ isDualizingComplex_single_self_of_isGorensteinRing hA hK, fun h ↦ ?_⟩
  let e : A ≃+* ULift.{v} A := ULift.ringEquiv.symm
  have : IsNoetherianRing (ULift.{v} A) := isNoetherianRing_of_ringEquiv A e
  exact ⟨_, isDualizingComplex_derivedExtensionScalars_ringEquiv e.symm _
    (isDualizingComplex_derivedExtensionScalars_ringEquiv e _ h)⟩

end Dualizing

end
