/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineEssentialSurjectivity
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal

/-!
# Finite Tor dimension of a ring map and of its spectrum

Finite Tor dimension of a ring map agrees with finite Tor dimension of the associated morphism of
affine schemes.

## Main results

* `AlgebraicGeometry.hasFiniteTorDimension_unit_specMap_iff`: a ring map `f : R → A` has finite Tor
  dimension if and only if the structure sheaf of `Spec A` has finite Tor dimension over the
  inverse image of the structure sheaf of `Spec R`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0DHY.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

open AffinePerfectDescent AffineRelativeTorAmplitude

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived sheafification of the module `A` in degree `0` is the structure sheaf of `Spec A` in
degree `0`. -/
def tildeObjSingleIso (A : Type u) [CommRing A] :
    tildeObj A ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      (DerivedCategory.singleFunctor (Spec (CommRingCat.of A)).Modules 0).obj
        (SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf) :=
  DerivedCategory.Q.mapIso
      (((tilde.functor (CommRingCat.of A)).mapCochainComplexSingleFunctor 0).app
        (ModuleCat.of A A)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso tildeSelf

/-- A ring map `f : R → A` has finite Tor dimension if and only if the structure sheaf of `Spec A`
has finite Tor dimension over the inverse image of the structure sheaf of `Spec R`.  This is
Stacks 0DHY (AxiomMath's `hasTorAmplitude_relativeComplex_iff`) for the module `A` in degree `0`. -/
theorem hasFiniteTorDimension_unit_specMap_iff {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) :
    DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
        (RingedSpace.inverseImage (Spec (CommRingCat.of R)).toRingedSpace
          (Spec.map (CommRingCat.ofHom f)).base)
        ((Spec.map (CommRingCat.ofHom f)).derivedScalarRestriction.obj
          ((DerivedCategory.singleFunctor (Spec (CommRingCat.of A)).Modules 0).obj
            (SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf))) ↔
      HasFiniteTorDimensionRingHom f := by
  let : Algebra R A := f.toAlgebra
  let e := (specMap R A).derivedScalarRestriction.mapIso (tildeObjSingleIso A).symm ≪≫
    derivedScalarRestrictionTildeIso R A _
  let e' := DerivedCategory.Q.mapIso
    (((ModuleCat.restrictScalars (algebraMap R A)).mapCochainComplexSingleFunctor 0).app
        (ModuleCat.of A A) ≪≫
      (CochainComplex.singleFunctor _ 0).mapIso
        (DCAG.TorAmplitude.FaithfullyFlat.restrictScalarsSelfEquiv R A).toModuleIso)
  refine exists₂_congr fun a b ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e' a b
      ((hasTorAmplitude_relativeComplex_iff R A _ a b).1
        (DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso.{u, u + 1} h e.symm))
  · exact DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso.{u, u + 1}
      ((hasTorAmplitude_relativeComplex_iff R A _ a b).2
        (BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e'.symm a b h)) e

end AlgebraicGeometry
