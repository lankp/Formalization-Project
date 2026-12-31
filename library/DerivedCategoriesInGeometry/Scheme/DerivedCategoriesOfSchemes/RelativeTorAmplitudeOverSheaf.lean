/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeOverSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk

/-!
# Tor amplitude over `f⁻¹𝒪_S` and Tor amplitude over the base, stalkwise

Let `f : X ⟶ S` be a morphism of schemes and `E` an object of `D(𝒪_X)`. Reading `E` as an object
of `D(f⁻¹𝒪_S)` and asking for Tor amplitude in `[a, b]` on the ringed space `(X, f⁻¹𝒪_S)` is the
same as asking that every stalk complex of `E`, read over the local ring `𝒪_{S, f x}`, has Tor
amplitude in `[a, b]`, which is `AlgebraicGeometry.HasTorAmplitudeOver`.

## Main results

* `AlgebraicGeometry.hasTorAmplitude_derivedScalarRestriction_iff_hasTorAmplitudeOver`: the
  equivalence, for every interval.

## References

* [Stacks, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For a complex `K` that represents `E`, the stalk complex of `K` at `x` over `𝒪_{S, f x}`
represents the derived stalk of `E` with scalars restricted along the stalk map of `f`. -/
def relativeStalkComplexDerivedStalkIso (K : CochainComplex X.Modules ℤ)
    (E : DerivedCategory X.Modules) (e : DerivedCategory.Q.obj K ≅ E) (x : X) :
    DerivedCategory.Q.obj (relativeStalkComplex f K x) ≅
      (ModuleCat.restrictScalars.{u}
          ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
            (f.stalkMap x).hom)).mapDerivedCategory.obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj E) :=
  DerivedCategory.Q.mapIso
      (((ModuleCat.restrictScalars (f.stalkMap x).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).mapIso (stalkComplexIso x K).symm ≪≫
        ((NatIso.mapHomologicalComplex
          (ModuleCat.restrictScalarsComp'.{u} (f.stalkMap x).hom
            (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom
            ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
              (f.stalkMap x).hom) rfl) (ComplexShape.up ℤ)).app _).symm) ≪≫
    ((ModuleCat.restrictScalars.{u}
        ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
          (f.stalkMap x).hom)).mapDerivedCategoryFactors.app _).symm ≪≫
    (ModuleCat.restrictScalars.{u}
        ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
          (f.stalkMap x).hom)).mapDerivedCategory.mapIso
      (((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategoryFactors.app K).symm ≪≫
        (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.mapIso e)

/-- An object `E` of `D(𝒪_X)` has Tor amplitude in `[a, b]` over `S` if and only if at every point
`x` its derived stalk has Tor amplitude in `[a, b]` over `𝒪_{S, f x}`. -/
theorem hasTorAmplitudeOver_iff_forall_derivedStalk (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver f E a b ↔ ∀ x : X,
      HasTorAmplitudeCanonical (ToType (S.presheaf.stalk (f.base x)))
        ((ModuleCat.restrictScalars.{u}
            ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
              (f.stalkMap x).hom)).mapDerivedCategory.obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj E)) a b := by
  constructor
  · rintro ⟨K, ⟨e⟩, hK⟩ x
    exact BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      (relativeStalkComplexDerivedStalkIso f K E e x) a b
      ((hasTorAmplitudeCanonical_iff_lift _ _ a b).2 (hK x))
  · intro h
    refine ⟨DerivedCategory.Q.objPreimage E, ⟨DerivedCategory.Q.objObjPreimageIso E⟩,
      fun x ↦ (hasTorAmplitudeCanonical_iff_lift _ _ a b).1 ?_⟩
    exact BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      (relativeStalkComplexDerivedStalkIso f _ E (DerivedCategory.Q.objObjPreimageIso E) x).symm
      a b (h x)

/-- An object `E` of `D(𝒪_X)`, considered in `D(f⁻¹𝒪_S)`, has Tor amplitude in `[a, b]` on the
ringed space `(X, f⁻¹𝒪_S)` if and only if it has Tor amplitude in `[a, b]` over `S`. -/
theorem hasTorAmplitude_derivedScalarRestriction_iff_hasTorAmplitudeOver
    (E : DerivedCategory X.Modules) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude
        (RingedSpace.inverseImage S.toRingedSpace f.base)
        ((Scheme.Hom.derivedScalarRestriction f).obj E) a b ↔
      HasTorAmplitudeOver f E a b :=
  ((DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff _ _
      a b).trans (forall_congr' fun x ↦
        Scheme.Hom.hasTorAmplitudeCanonical_derivedStalk_relative_iff f x E a b)).trans
    (hasTorAmplitudeOver_iff_forall_derivedStalk f E a b).symm

/-- Finite Tor dimension over `f⁻¹𝒪_S` is finite Tor dimension over the base. -/
theorem hasFiniteTorDimension_derivedScalarRestriction_iff (E : DerivedCategory X.Modules) :
    DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
        (RingedSpace.inverseImage S.toRingedSpace f.base)
        ((Scheme.Hom.derivedScalarRestriction f).obj E) ↔
      ∃ a b : ℤ, HasTorAmplitudeOver f E a b :=
  exists_congr fun a ↦ exists_congr fun b ↦
    hasTorAmplitude_derivedScalarRestriction_iff_hasTorAmplitudeOver f E a b

end AlgebraicGeometry
