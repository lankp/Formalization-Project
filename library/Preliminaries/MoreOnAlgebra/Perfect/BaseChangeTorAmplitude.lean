/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BaseChangeTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CompositionCanonical

/-!
# Tor amplitude under exact functors

An exact functor between categories of modules that preserves flat modules preserves the bounds of
the Tor amplitude. So Tor amplitude in `[a, b]` is unchanged by restriction of scalars along an
isomorphism and by a change of the universe.

## References

* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 066L](https://stacks.math.columbia.edu/tag/066L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.BaseChangeTorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-- Tor amplitude in `[a, b]` passes along an isomorphism of `D(R)`. -/
theorem hasTorAmplitudeCanonical_of_iso
    {R : Type u} [CommRing R]
    {E F : DerivedCategory (ModuleCat.{u} R)} (e : E ≅ F) (a b : ℤ)
    (hE : HasTorAmplitudeCanonical R E a b) :
    HasTorAmplitudeCanonical R F a b :=
  (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R F a b).2
    (hasFlatRepresentative_of_iso e
      ((hasTorAmplitudeCanonical_iff_hasFlatRepresentative R E a b).1 hE))

/-- An exact functor that preserves flat modules preserves Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitudeCanonical_map_of_preservesFlat
    {R S : Type u} [CommRing R] [CommRing S]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M : ModuleCat.{u} R, Module.Flat R M → Module.Flat S (F.obj M))
    (E : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hE : HasTorAmplitudeCanonical R E a b) :
    HasTorAmplitudeCanonical S (F.mapDerivedCategory.obj E) a b := by
  obtain ⟨K, hflat, hge, hle, ⟨e⟩⟩ :=
    (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R E a b).mp hE
  exact (hasTorAmplitudeCanonical_iff_hasFlatRepresentative S _ a b).mpr
    ⟨(F.mapHomologicalComplex (.up ℤ)).obj K, fun i ↦ hF (K.X i) (hflat i), inferInstance,
      inferInstance, ⟨F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K⟩⟩

/-- If an object of `D(R)` has Tor amplitude in `[a, b]`, then so has its image in `D(ULift R)`. -/
theorem hasTorAmplitudeCanonical_moduleLift
    {R : Type u} [CommRing R] (E : DerivedCategory (ModuleCat.{u} R))
    (a b : ℤ) (hE : HasTorAmplitudeCanonical R E a b) :
    HasTorAmplitudeCanonicalLift.{u, u, u} E a b := by
  refine hasTorAmplitudeCanonical_map_of_preservesFlat (moduleLift.{u, u, u} R) ?_ E a b hE
  intro M hM
  change Module.Flat (ULift.{u} R) (ULift.{u} M)
  exact Module.Flat.ulift_left_iff.mpr (Module.Flat.ulift_right_iff.mpr hM)

/-- Restriction of scalars along a ring isomorphism preserves Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitudeCanonical_restrictScalars_ringEquiv
    {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (E : DerivedCategory (ModuleCat.{u} S)) (a b : ℤ)
    (hE : HasTorAmplitudeCanonical S E a b) :
    HasTorAmplitudeCanonical R
      ((ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj E) a b := by
  apply hasTorAmplitudeCanonical_map_of_preservesFlat _ _ E a b hE
  intro M hM
  let : Algebra R S := e.toRingHom.toAlgebra
  let N := (ModuleCat.restrictScalars e.toRingHom).obj M
  let : Module S N := M.isModule
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat S N := hM
  have : Module.Flat R S := RingHom.Flat.of_bijective e.bijective
  exact Module.Flat.trans R S N

/-- If the image in `D(ULift R)` of a complex of `R`-modules has Tor amplitude in `[a, b]`, then so
has the complex. -/
theorem hasTorAmplitudeCanonical_of_moduleLift
    {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (a b : ℤ) (hK : HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj K) a b) :
    HasTorAmplitudeCanonical R (DerivedCategory.Q.obj K) a b := by
  let F := moduleLift.{u, u, u} R
  let U := ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{u} R ≃+* R).symm.toRingHom
  have h := hasTorAmplitudeCanonical_restrictScalars_ringEquiv
    (ULift.ringEquiv : ULift.{u} R ≃+* R).symm
    (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) a b hK
  let e : ((U.mapHomologicalComplex (.up ℤ)).obj
      ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≅ K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (ULift.moduleEquiv : ULift.{u} (K.X i) ≃ₗ[R] K.X i).toModuleIso)
      (by intro i j hij; ext m; rfl)
  exact hasTorAmplitudeCanonical_of_iso
    (U.mapDerivedCategory.mapIso (F.mapDerivedCategoryFactors.app K) ≪≫
      U.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso e) a b h

end AlgebraicGeometry.BaseChangeTorAmplitude
