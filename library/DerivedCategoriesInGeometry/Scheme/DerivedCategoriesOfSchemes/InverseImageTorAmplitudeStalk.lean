/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/InverseImageTorAmplitudeStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectDerivedSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorAmplitudeOnOpens
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom

/-!
# Relative Tor amplitude and open immersions of the base

Let `f : X ⟶ S` be a morphism of schemes and `E` an object of `D(𝒪_X)`. That `E` has Tor amplitude
in `[a, b]` over `S` is a condition on the stalks `E_x`, read over `𝒪_{S, f x}`. It does not change
when `f` is composed with an open immersion `S ⟶ T`, since this changes the local rings by
isomorphisms.

## Main results

* `AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeCanonicalLift_restrictScalars_extendScalars_iff`:
  extending scalars along a ring isomorphism does not change Tor amplitude.
* `AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeOver_comp_iff_of_isOpenImmersion`: the invariance
  under open immersions of the base.

## References

* [The Stacks Project, Lemma 36.35.3 (0DI2)](https://stacks.math.columbia.edu/tag/0DI2)
* [The Stacks Project, Definition 20.48.1 (08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [The Stacks Project, Lemma 20.48.5 (09U9)](https://stacks.math.columbia.edu/tag/09U9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude
open scoped AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace DCAG.TorAmplitude

/-- Tor amplitude of the lift of an object of `D(R)` is invariant under isomorphism. -/
private theorem hasTorAmplitudeCanonicalLift_iff_of_iso {R : Type u} [CommRing R]
    {K L : DerivedCategory (ModuleCat.{u} R)} (e : K ≅ L) (a b : ℤ) :
    HasTorAmplitudeCanonicalLift.{u, u, u} K a b ↔ HasTorAmplitudeCanonicalLift.{u, u, u} L a b :=
  ⟨hasTorAmplitudeCanonicalLift_of_iso e a b, hasTorAmplitudeCanonicalLift_of_iso e.symm a b⟩

/-- Extending scalars along a ring isomorphism and restricting along the composite does not
change Tor amplitude, in either direction. If `τ = ρ ∘ σ` with `ρ` the ring map of an
isomorphism, a complex extended along `ρ` and restricted along `τ` has Tor amplitude in `[a, b]`
exactly when the complex restricted along `σ` does. -/
theorem hasTorAmplitudeCanonicalLift_restrictScalars_extendScalars_iff
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (σ : R →+* A) (ρ : A →+* B) (τ : R →+* B) (e : A ≃+* B)
    (he : e.toRingHom = ρ) (hτ : τ = ρ.comp σ)
    (Z : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars τ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z))) a b ↔
      HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)) a b := by
  subst he
  have hiso := DerivedCategory.Q.mapIso
    ((Functor.mapHomologicalComplexCompIso (ModuleCat.extendRestrictScalarsCompIso σ τ e hτ)
      (ComplexShape.up ℤ)).app Z)
  exact hasTorAmplitudeCanonicalLift_iff_of_iso hiso a b

end DCAG.TorAmplitude

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### The ringed-space reading at a point -/

/-- The stalk functor of the inverse-image ringed space `(X, f⁻¹𝒪_S)` at a point `y` of `X` is
additive. -/
local instance additive_stalkFunctor_inverseImage_torAmplitude (y : X) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y).Additive :=
  RingedSpace.additive_stalkFunctor (RingedSpace.inverseImage S.toRingedSpace f.base) y

/-- The stalk functor of the inverse-image ringed space `(X, f⁻¹𝒪_S)` at a point `y` of `X`
preserves finite limits. -/
local instance preservesFiniteLimits_stalkFunctor_inverseImage_torAmplitude (y : X) :
    PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y) :=
  RingedSpace.preservesFiniteLimits_stalkFunctor
    (RingedSpace.inverseImage S.toRingedSpace f.base) y

/-- The stalk functor of the inverse-image ringed space `(X, f⁻¹𝒪_S)` at a point `y` of `X`
preserves finite colimits. -/
local instance preservesFiniteColimits_stalkFunctor_inverseImage_torAmplitude (y : X) :
    PreservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y) :=
  RingedSpace.preservesFiniteColimits_stalkFunctor
    (RingedSpace.inverseImage S.toRingedSpace f.base) y

attribute [local instance] commRing_stalk_inverseImage_at

/-! ### The stalkwise reading under restriction to an open -/

/-- Tor amplitude over the base is unchanged by composing the base morphism with an open
immersion. -/
theorem hasTorAmplitudeOver_comp_iff_of_isOpenImmersion {Y Z : Scheme.{u}}
    (g : X ⟶ Y) (d : Y ⟶ Z) [IsOpenImmersion d] (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver (g ≫ d) E a b ↔ HasTorAmplitudeOver g E a b := by
  have key : ∀ (K : CochainComplex X.Modules ℤ) (x : X),
      HasTorAmplitudeCanonicalLift.{u, u, u}
          (DerivedCategory.Q.obj (relativeStalkComplex (g ≫ d) K x)) a b ↔
        HasTorAmplitudeCanonicalLift.{u, u, u}
          (DerivedCategory.Q.obj (relativeStalkComplex g K x)) a b := fun K x ↦
    hasTorAmplitudeCanonicalLift_restrictScalars_comp_iff (g.stalkMap x).hom
      (d.stalkMap (g.base x)).hom ((g ≫ d).stalkMap x).hom
      (asIso (d.stalkMap (g.base x))).commRingCatIsoToRingEquiv rfl
      (DCAG.ModuleSkyscraper.stalkMap_hom_comp g d x) _ a b
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun x ↦ (key K x).1 (h x)⟩,
    fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun x ↦ (key K x).2 (h x)⟩⟩

end AlgebraicGeometry.Scheme.Hom
