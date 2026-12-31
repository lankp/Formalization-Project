/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/
AffineSchemeTorDimensionAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.AffineSchemeTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.PropertiesOfSchemes.Extend.GraphKernel
import Preliminaries.Tags.StacksAttribute

/-!
# Tor dimension of a derived direct image along a morphism of affine schemes

Let `h : Z ⟶ W` be a morphism of affine schemes such that `Γ(Z, 𝒪_Z)` has finite Tor dimension over
`Γ(W, 𝒪_W)`, and `B` an object of `D(𝒪_Z)` with quasi-coherent cohomology and finite Tor dimension.
Then `Rh_*B` has finite Tor dimension on `W`.  See also [Stacks, Tag 08EV].

## Main results

* `AlgebraicGeometry.hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_of_torAmplitude`:
  this statement.

## References

* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.TorAmplitude
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Finite Tor dimension of `Rh_*B`** for a morphism `h : Z ⟶ W` of affine schemes such that
`Γ(Z, 𝒪_Z)` has finite Tor dimension over `Γ(W, 𝒪_W)`, and an object `B` of `D(𝒪_Z)` with
quasi-coherent cohomology and finite Tor dimension.  See also [Stacks, Tag 08EV] and
[SGA 5, III, 6.3]. -/
theorem hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_of_torAmplitude
    {Z W : Scheme.{u}} [IsAffine Z] [IsAffine W] (h : Z ⟶ W)
    (hφ : letI : Algebra Γ(W, ⊤) Γ(Z, ⊤) := (h.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
      ∃ c d : ℤ, HasTorAmplitudeCanonical Γ(W, ⊤)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(W, ⊤)) 0).obj
          ((ModuleCat.restrictScalars (algebraMap Γ(W, ⊤) Γ(Z, ⊤))).obj
            (ModuleCat.of Γ(Z, ⊤) Γ(Z, ⊤)))) c d)
    (B : DerivedCategory Z.Modules)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Z.Modules i).obj B).IsQuasicoherent)
    (hTor : HasFiniteTorDimension Z.toRingedSpace B) :
    HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward h).obj B) := by
  have hle : (⊤ : Z.Opens) ≤ h ⁻¹ᵁ ⊤ := by simp
  have hAqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor (Spec Γ(Z, ⊤)).Modules i).obj
      ((Scheme.Modules.restrictFunctor Z.isoSpec.inv).mapDerivedCategory.obj B)).IsQuasicoherent :=
    isQuasicoherent_homology_restrictFunctor_mapDerivedCategory Z.isoSpec.inv hqc
  have hAtor : HasFiniteTorDimension (Spec Γ(Z, ⊤)).toRingedSpace
      ((Scheme.Modules.restrictFunctor Z.isoSpec.inv).mapDerivedCategory.obj B) := by
    obtain ⟨a, b, hab⟩ := hTor
    exact ⟨a, b, (hasTorAmplitude_restrictFunctor_iso_iff Z.isoSpec.symm B a b).2 hab⟩
  obtain ⟨a, b, hab⟩ := hasFiniteTorDimension_schemeDerivedPushforward_specMap
    (h.appLE ⊤ ⊤ hle) hφ _ (exists_tildeComplex_iso Γ(Z, ⊤) _ hAqc) hAtor
  refine ⟨a, b, (hasTorAmplitude_restrictFunctor_iso_iff W.isoSpec.symm _ a b).1 ?_⟩
  exact HasTorAmplitude.of_iso (X := (Spec Γ(W, ⊤)).toRingedSpace) hab
    (schemeDerivedPushforwardRestrictOpenIso h W.isoSpec.inv (Spec.map (h.appLE ⊤ ⊤ hle))
      Z.isoSpec.inv (isPullback_isoSpec h hle) B)

end AlgebraicGeometry

end
