/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectPerfectObjectsCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorTorAmplitudeOver
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectTriangulated
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedCharacterization
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedTensorProduct

/-!
# Perfect objects are perfect relative to the base, at the derived tensor product of Stacks 06YU

Let `f : X ⟶ S` be a morphism of schemes which is flat and locally of finite presentation. We
prove the two assertions of [Stacks, Tag 0DI4], relative perfectness being read at the canonical
certificate family `AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily`,
the derived tensor product of each open subspace of `(X, f⁻¹𝒪_S)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeCanonical_derivedStalk_base_of_flat`: for `f` flat,
  Tor amplitude of a derived stalk over the local ring of `X` gives the same Tor amplitude over
  the local ring of `S`.
* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_canonical_of_isPerfect`: a perfect object
  of `D(𝒪_X)` is perfect relative to `S`.

## References

* [Stacks Project, Tag 0DI4](https://stacks.math.columbia.edu/tag/0DI4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
  StrictlyPerfect

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

section Faithful

attribute [local instance 10000] HasDerivedCategory.standard

/-- Restriction of scalars along a ring homomorphism is additive. -/
local instance (priority := 10000) additive_restrictScalars_0DI4
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    (ModuleCat.restrictScalars.{u} φ).Additive :=
  ⟨fun {_ _} {_ _} => rfl⟩

/-- Restriction of scalars along a ring homomorphism preserves finite limits. -/
local instance (priority := 10000) preservesFiniteLimits_restrictScalars_0DI4
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} φ) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteLimits φ

/-- Restriction of scalars along a ring homomorphism preserves finite colimits. -/
local instance (priority := 10000) preservesFiniteColimits_restrictScalars_0DI4
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u} φ) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits φ

attribute [local instance] commRing_stalk_structure_at

/-- For `f` flat, if the derived stalk of `E` at `y` has Tor amplitude in `[a, b]` over the stalk
ring of `𝒪_X`, then its restriction of scalars along `𝒪_{S, f y} ⟶ 𝒪_{X, y}` has Tor amplitude in
`[a, b]` over `𝒪_{S, f y}`. -/
theorem hasTorAmplitudeCanonical_derivedStalk_base_of_flat [Flat f]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) (y : X) (a b : ℤ)
    (h : DCAG.TorAmplitude.HasTorAmplitudeCanonical
      (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafOfRings.{u} X.toRingedSpace).obj y))
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafOfRings.{u} X.toRingedSpace) y).mapDerivedCategory.obj E) a b) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical (ToType (S.presheaf.stalk (f.base y)))
      ((ModuleCat.restrictScalars.{u}
          ((SemilinearStalk.commStalkRingEquiv X.presheaf y).symm.toRingHom.comp
            (f.stalkMap y).hom)).mapDerivedCategory.obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) y).mapDerivedCategory.obj E)) a b := by
  have hφ : ((SemilinearStalk.commStalkRingEquiv X.presheaf y).symm.toRingHom.comp
      (f.stalkMap y).hom).Flat :=
    RingHom.Flat.comp (Flat.stalkMap f y)
      (RingHom.Flat.of_bijective (SemilinearStalk.commStalkRingEquiv X.presheaf y).symm.bijective)
  have key : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat →
      ∀ M : ModuleCat.{u} B, Module.Flat B M →
        Module.Flat A ((ModuleCat.restrictScalars.{u} φ).obj M) := by
    intro A B _ _ φ hφ M hM
    let := φ.toAlgebra
    have : Module.Flat A B := hφ
    have : Module.Flat B ((ModuleCat.restrictScalars.{u} φ).obj M) := hM
    have : IsScalarTower A B ((ModuleCat.restrictScalars.{u} φ).obj M) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact Module.Flat.trans A B ((ModuleCat.restrictScalars.{u} φ).obj M)
  exact BaseChangeTorAmplitude.hasTorAmplitudeCanonical_map_of_preservesFlat _ (key _ hφ) _ a b h

/-- Let `f : X ⟶ S` be a morphism of schemes which is flat and locally of finite presentation. A
perfect object of `D(𝒪_X)` is `S`-perfect, relative perfectness being read at the derived tensor
product of Stacks 06YU on each open subspace of `(X, f⁻¹𝒪_S)`. -/
theorem isPerfectRelativeTo_canonical_of_isPerfect [Flat f] [LocallyOfFinitePresentation f]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) (hE : RingedSpace.IsPerfect E) :
    f.IsPerfectRelativeTo (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily _) E := by
  refine ⟨hE.isPseudoCoherent, ?_⟩
  obtain ⟨I, U, hU, h⟩ :=
    DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_of_isPerfect E hE
  refine (locallyHasFiniteTorDimension_derivedScalarRestriction_iff_exists_cover f _
    (isGenuineRelativeTensorFamily_canonical f) E).2 ⟨I, U, hU, fun i => ?_⟩
  obtain ⟨a, b, hab⟩ := h i
  refine ⟨a, b, fun y hy => (hasTorAmplitudeCanonical_derivedStalk_relative_iff f y E a b).2 ?_⟩
  exact hasTorAmplitudeCanonical_derivedStalk_base_of_flat f E y a b
    ((DCAG.Thickenings.hasTorAmplitude_restrictModules_iff_forall_stalk X.toRingedSpace (U i) E
      a b).1 hab y hy)

end Faithful

end Scheme.Hom

end AlgebraicGeometry

end
