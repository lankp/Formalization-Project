/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/MvPolynomialBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory

/-!
# Dualizing complexes over polynomial rings in finitely many variables

The extension of scalars of a dualizing complex from `R` to `R[x₁, …, xₙ]` is a dualizing complex.
This follows from the case of one variable by induction.

## Main definitions

* `Dualizing.mvPolynomialExtension`: the extension of scalars from `R` to `R[x₁, …, xₙ]` on derived
  categories.

## Main results

* `Dualizing.mvPolynomialBaseChange_isDualizingComplex`: it preserves dualizing complexes.

## References

* [Stacks Project, Tag 0A7J](https://stacks.math.columbia.edu/tag/0A7J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe u

/-- The extension of scalars from `R` to the polynomial algebra in `n` variables, on derived
categories. -/
noncomputable def mvPolynomialExtension (R : Type u) [CommRing R] (n : ℕ) :
    DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} (MvPolynomial (Fin n) R)) :=
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
      (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  (ModuleCat.extendScalars.{u, u, u}
    (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)).mapDerivedCategory

/-- If no lift of the universe is needed, `Dualizing.polynomialBaseChange` is the extension of
scalars. -/
private noncomputable def polynomialBaseChangeIso {R : Type u} [CommRing R]
    [PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (Polynomial.C : R →+* Polynomial R))]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    polynomialBaseChange K ≅ (ModuleCat.extendScalars.{u, u, u}
      (Polynomial.C : R →+* Polynomial R)).mapDerivedCategory.obj K :=
  (mapDerivedCategoryCompNatIso (ModuleCat.uliftFunctor.{u, u} R) _ _
    (Functor.isoWhiskerRight (NatIso.ofComponents
      (fun M ↦ (ULift.moduleEquiv (R := R) (M := M)).toModuleIso) fun _ ↦ rfl :
        ModuleCat.uliftFunctor.{u, u} R ≅ 𝟭 _) _ ≪≫ Functor.leftUnitor _)).app K

/-- **Stacks, Tag 0A7J**, for finitely many variables: the extension of scalars of a dualizing
complex from `R` to `R[x₁, …, xₙ]` is a dualizing complex. -/
theorem mvPolynomialBaseChange_isDualizingComplex {R : Type u} [CommRing R] [IsNoetherianRing R]
    (n : ℕ) (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsDualizingComplex K) :
    IsDualizingComplex ((mvPolynomialExtension R n).obj K) := by
  have (n : ℕ) : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
      (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  induction n with
  | zero => exact isDualizingComplex_extendScalars_of_bijective _
              ⟨MvPolynomial.C_injective _ _, MvPolynomial.C_surjective _⟩ K hK
  | succ n ih =>
    let P := MvPolynomial (Fin n) R
    let e : Polynomial P →+* MvPolynomial (Fin (n + 1)) R := (MvPolynomial.finSuccEquiv R n).symm
    have he : Function.Bijective e := (MvPolynomial.finSuccEquiv R n).symm.bijective
    have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
        (Polynomial.C : P →+* Polynomial P)) :=
      ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
        (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let c : R →+* Polynomial P := Polynomial.C.comp MvPolynomial.C
    have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} c) :=
      ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
        ((RingHom.flat_algebraMap_iff (R := R) (S := P)).mpr inferInstance |>.comp
          ((RingHom.flat_algebraMap_iff (R := P) (S := Polynomial P)).mpr inferInstance))
    have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} e) :=
      ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _ (.of_bijective he)
    have h := isDualizingComplex_of_iso
      (polynomialBaseChangeIso _ ≪≫
        (extendScalarsCompMapDerivedCategoryIso MvPolynomial.C Polynomial.C c rfl).app K)
      (polynomialBaseChange_isDualizingComplex _ ih)
    exact isDualizingComplex_of_iso
      ((extendScalarsCompMapDerivedCategoryIso c e MvPolynomial.C
        (MvPolynomial.finSuccEquiv_comp_C_eq_C n)).app K)
      (isDualizingComplex_extendScalars_of_bijective e he _ h)

end Dualizing
