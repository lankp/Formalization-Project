/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeCompObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings

/-!
# Tor amplitude and an isomorphism of the base ring

Let `ρ : R →+* S` be the ring map of an isomorphism, `σ : S →+* A` and `τ = σ ∘ ρ`. An object of
`D(A)` has Tor amplitude in `[a, b]` over `R` along `τ` if and only if it has Tor amplitude in
`[a, b]` over `S` along `σ`.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_restrictScalars_comp_obj_iff`: the statement.

## References

* [Stacks Project, Lemma 15.65.2 (0652)](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Lemma 15.65.6 (0654)](https://stacks.math.columbia.edu/tag/0654)
* [Stacks Project, Section 15.66 (066K)](https://stacks.math.columbia.edu/tag/066K)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.TorAmplitude

/-- Restriction of scalars of an object of `D(A)` along a ring homomorphism, compared with
`DerivedCategory.Q` of the degreewise restriction of a representative. -/
private def restrictScalarsObjIso {A B : Type u} [CommRing A] [CommRing B] (φ : B →+* A)
    (E : DerivedCategory (ModuleCat.{u} A)) :
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj E ≅
      DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (DerivedCategory.Q.objPreimage E)) :=
  (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.app _

/-- Let `τ = σ ∘ ρ`, where `ρ` is the ring map of an isomorphism `e : R ≃+* S`. An object `E`
restricted along `τ` has Tor amplitude in `[a, b]` over `R` if and only if `E` restricted along `σ`
has Tor amplitude in `[a, b]` over `S`. -/
public theorem hasTorAmplitudeCanonical_restrictScalars_comp_obj_iff
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    (σ : S →+* A) (ρ : R →+* S) (τ : R →+* A) (e : R ≃+* S)
    (he : e.toRingHom = ρ) (hτ : τ = σ.comp ρ)
    (E : DerivedCategory (ModuleCat.{u} A)) (a b : ℤ) :
    HasTorAmplitudeCanonical R
        ((ModuleCat.restrictScalars.{u} τ).mapDerivedCategory.obj E) a b ↔
      HasTorAmplitudeCanonical S
        ((ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj E) a b := by
  rw [hasTorAmplitudeCanonical_iff_lift, hasTorAmplitudeCanonical_iff_lift]
  refine Iff.trans ⟨fun h ↦ hasTorAmplitudeCanonicalLift_of_iso
      (restrictScalarsObjIso τ E) a b h,
    fun h ↦ hasTorAmplitudeCanonicalLift_of_iso (restrictScalarsObjIso τ E).symm a b h⟩ ?_
  refine Iff.trans
    (hasTorAmplitudeCanonicalLift_restrictScalars_comp_iff σ ρ τ e he hτ
      (DerivedCategory.Q.objPreimage E) a b) ?_
  exact ⟨fun h ↦ hasTorAmplitudeCanonicalLift_of_iso (restrictScalarsObjIso σ E).symm a b h,
    fun h ↦ hasTorAmplitudeCanonicalLift_of_iso (restrictScalarsObjIso σ E) a b h⟩

end DCAG.TorAmplitude
