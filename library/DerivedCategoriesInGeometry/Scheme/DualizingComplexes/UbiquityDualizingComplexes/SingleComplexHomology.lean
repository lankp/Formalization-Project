/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UbiquityDualizingComplexes/SingleComplexHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Noetherian
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.DerivedDual
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom

/-!
# Morphisms and the cohomology of the derived internal Hom

Let `R` be a commutative ring. For `X` in `D(R)`, `Hom(R, X) ≃ H⁰(X)`. So `Hom(X, Y) = 0` if and
only if `H⁰(RHom(X, Y)) = 0`.

## Main results

* `Dualizing.subsingleton_hom_iff_isZero_homology_derivedInternalHom`

## References

* [Stacks Project, Tag 0DWC](https://stacks.math.columbia.edu/tag/0DWC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

noncomputable section

/-- The ring `R` in degree zero, as a complex. -/
private abbrev baseUnitComplex (R : Type u) [CommRing R] :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)

/-- The ring `R` in degree zero, as an object of `D(R)`. -/
private abbrev baseUnitObject (R : Type u) [CommRing R] : DerivedCategory (ModuleCat.{u} R) :=
  DerivedCategory.Q.obj (baseUnitComplex R)

/-- The class of `1` in `H⁰(R)`. -/
private def baseUnitHomologyClass (R : Type u) [CommRing R] :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj (baseUnitObject R) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0).inv.app
      (baseUnitComplex R) <|
    (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{u} R)
      (ComplexShape.up ℤ) 0).inv.app (ModuleCat.of R R) (1 : R)

/-- The map `Hom(R, X) → H⁰(X)` that evaluates at the class of `1`. -/
private def baseUnitToHomology (R : Type u) [CommRing R]
    (X : DerivedCategory (ModuleCat.{u} R)) :
    (baseUnitObject R ⟶ X) →+
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj X : Type u) where
  toFun f := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map f
    (baseUnitHomologyClass R)
  map_zero' := by simp [baseUnitHomologyClass]
  map_add' f g := by simp [baseUnitHomologyClass]

/-- The map `Hom(R, X) → H⁰(X)` is bijective. -/
private theorem baseUnitToHomology_bijective (R : Type u) [CommRing R]
    (X : DerivedCategory (ModuleCat.{u} R)) :
    Function.Bijective (baseUnitToHomology R X) := by
  let P := ModuleCat.of R R
  let M := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj X
  exact ((LinearMap.ringLmapEquivSelf R R M).bijective.comp
    (ModuleCat.homLinearEquiv (M := P) (N := M) (S := R)).bijective).comp
    (DCAG.Perfect.single_derived_homology_bijective P X 0)

/-- `Hom(X, Y) = 0` if and only if `H⁰(RHom(X, Y)) = 0`, for modules in the universe of `R`. -/
private theorem subsingleton_hom_iff_isZero_homology_derivedHom
    {R : Type u} [CommRing R] (X Y : DerivedCategory (ModuleCat.{u} R)) :
    Subsingleton (X ⟶ Y) ↔
      Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (Opposite.op X, Y))) := by
  let D := DCAG.DerivedHom.derivedHomAdjunction (R := R)
  let H := D.hom.obj (Opposite.op X, Y)
  let e : (baseUnitObject R ⟶ H) ≃ ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} R) 0).obj H : Type u) :=
    Equiv.ofBijective (baseUnitToHomology R H) (baseUnitToHomology_bijective R H)
  exact ((D.homZeroEquiv X Y).toEquiv.symm.trans e).subsingleton_congr.trans
    ModuleCat.isZero_iff_subsingleton.symm

/-- For `X` and `Y` in `D(R)`, `Hom(X, Y) = 0` if and only if `H⁰(RHom(X, Y)) = 0`. -/
public theorem subsingleton_hom_iff_isZero_homology_derivedInternalHom
    {R : Type u} [CommRing R] (X Y : DerivedCategory (ModuleCat.{max u v} R)) :
    Subsingleton (X ⟶ Y) ↔
      Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) 0).obj
        ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v} R).obj
          (Opposite.op X, Y))) := by
  let E := DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{u, max u v,
    max u v + 1} R
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ULift.ringEquiv : ULift.{max u v} R ≃+* R)
  let D := DCAG.DerivedHom.derivedHomAdjunctionULift.{u, max u v, max u v + 1} (R := R)
  let H := D.hom.obj (Opposite.op (E.functor.obj X), E.functor.obj Y)
  let H₀ := (DerivedCategory.homologyFunctor
    (ModuleCat.{max u v} (ULift.{max u v} R)) 0).obj H
  let HR := (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v} R).obj
    (Opposite.op X, Y)
  let HR₀ := (DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) 0).obj HR
  have hbridge : HR = e.inverse.mapDerivedCategory.obj H := rfl
  have hLift := subsingleton_hom_iff_isZero_homology_derivedHom
    (R := ULift.{max u v} R) (E.functor.obj X) (E.functor.obj Y)
  have hzeroEquiv : Limits.IsZero HR₀ ↔ Limits.IsZero H₀ :=
    ⟨fun h ↦ by
      simpa [H₀, HR, hbridge] using ((e.functor.map_isZero h).of_iso
        ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso e.functor 0).app HR)).of_iso
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{max u v} R)) 0).mapIso
          (E.counitIso.app H).symm),
    fun h ↦ by
      simpa [H₀, HR₀, HR, hbridge] using (e.inverse.map_isZero h).of_iso
        ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso e.inverse 0).app H)⟩
  exact (Equiv.ofBijective E.functor.map
    (E.fullyFaithfulFunctor.map_bijective X Y)).subsingleton_congr.trans
      (hLift.trans hzeroEquiv.symm)

end

end Dualizing
