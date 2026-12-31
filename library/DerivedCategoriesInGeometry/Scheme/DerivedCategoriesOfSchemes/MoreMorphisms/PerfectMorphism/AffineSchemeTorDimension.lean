/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineSchemeTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, names of modules;
docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOpenBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.AffineBaseTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineDerivedPresentation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
import Preliminaries.Tags.StacksAttribute

/-!
# Tor dimension of a derived direct image along a perfect morphism of affine schemes

Let `h : Z ⟶ W` be a perfect morphism of affine schemes and `B` an object of `D(𝒪_Z)` with
quasi-coherent cohomology and finite Tor dimension.  Then `Rh_*B` has finite Tor dimension on `W`.
See also [Stacks, Tag 08EV].

## Main results

* `AlgebraicGeometry.exists_tildeComplex_iso`: an object of `D(𝒪_{Spec R})` with quasi-coherent
  cohomology is the sheafification of a complex of `R`-modules.
* `AlgebraicGeometry.hasTorAmplitude_restrictFunctor_iso_iff`: Tor amplitude is invariant under
  isomorphisms of schemes.
* `AlgebraicGeometry.isPullback_isoSpec`: a morphism of affine schemes is isomorphic to the morphism
  of the spectra of the global sections.
* `AlgebraicGeometry.hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine`: `Rh_*B` has finite
  Tor dimension.

## References

* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.TorAmplitude
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Quasi-coherent cohomology on an affine scheme -/

/-- An object of `D(𝒪_{Spec R})` with quasi-coherent cohomology is the sheafification of a
complex of `R`-modules.  See also [Stacks, Tag 06Z0]. -/
theorem exists_tildeComplex_iso (R : CommRingCat.{u}) (A : DerivedCategory (Spec R).Modules)
    (hqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj A).IsQuasicoherent) :
    ∃ M : CochainComplex (ModuleCat.{u} R) ℤ, Nonempty (A ≅
      DerivedCategory.Q.obj (((tilde.functor R).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M)) := by
  have hiso : IsIso ((derivedTildeGlobalSectionsAdjunction R).val.counit.app A) :=
    isIso_derivedTildeGlobalSectionsAdjunction_counit_app R ⟨A, hqc⟩
  set M : DerivedCategory (ModuleCat.{u} R) := (derivedGlobalSectionsOver (𝟙 (Spec R))).obj A
  have e1 : (tilde.functor R).mapDerivedCategory.obj M ≅ A :=
    ((derivedTildeCompι R).app M).symm ≪≫ @asIso _ _ _ _ _ hiso
  refine ⟨DerivedCategory.Q.objPreimage M, ⟨e1.symm ≪≫ ?_⟩⟩
  exact (tilde.functor R).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso M).symm ≪≫
    (tilde.functor R).mapDerivedCategoryFactors.app (DerivedCategory.Q.objPreimage M)

/-! ### Transport of Tor amplitude along an isomorphism of schemes -/

/-- **Tor amplitude is invariant under isomorphisms of schemes**: for `e : A ≅ B`, an object of
`D(𝒪_B)` has Tor amplitude in `[a, b]` if and only if its restriction along `e` does. -/
theorem hasTorAmplitude_restrictFunctor_iso_iff {A B : Scheme.{u}} (e : A ≅ B)
    (T : DerivedCategory (StrictlyPerfect.OXMod.{u, u} B.toRingedSpace)) (a b : ℤ) :
    HasTorAmplitude A.toRingedSpace
        ((Scheme.Modules.restrictFunctor e.hom).mapDerivedCategory.obj T) a b ↔
      HasTorAmplitude B.toRingedSpace T a b := by
  rw [← DCAG.Cohomology.TransportAlongIso.hasTorAmplitude_derivedPullback_scheme_iff e T a b]
  have i := ((Scheme.Modules.derivedRestrictIsoDerivedPullback e.hom).app T).symm
  exact ⟨fun h ↦ HasTorAmplitude.of_iso (X := A.toRingedSpace) h i,
    fun h ↦ HasTorAmplitude.of_iso (X := A.toRingedSpace) h i.symm⟩

/-! ### A morphism of affine schemes as a morphism of spectra -/

/-- **A morphism of affine schemes is the morphism of spectra of its map on global sections**: for
`h : Z ⟶ W` with `Z` and `W` affine, the square
```
Spec Γ(Z, ⊤) --Spec (h.appLE ⊤ ⊤)--> Spec Γ(W, ⊤)
     |                                    |
 isoSpec.inv                         isoSpec.inv
     v                                    v
     Z -------------h---------------->    W
```
is cartesian. -/
theorem isPullback_isoSpec {Z W : Scheme.{u}} [IsAffine Z] [IsAffine W] (h : Z ⟶ W)
    (hle : (⊤ : Z.Opens) ≤ h ⁻¹ᵁ ⊤) :
    IsPullback Z.isoSpec.inv (Spec.map (h.appLE ⊤ ⊤ hle)) h W.isoSpec.inv := by
  rw [DCAG.AffineAlgebraEquivalence.appLE_top_top h hle]
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  have hn : Z.isoSpec.hom ≫ Spec.map h.appTop = h ≫ W.isoSpec.hom :=
    (Scheme.toSpecΓ_naturality h).symm
  rw [Iso.inv_comp_eq, ← Category.assoc, hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For a perfect morphism `h : Z ⟶ W` of affine schemes, `Γ(Z, 𝒪_Z)` has finite Tor dimension over
`Γ(W, 𝒪_W)`. -/
theorem exists_hasTorAmplitudeCanonical_appLE_top {Z W : Scheme.{u}} [IsAffine Z] [IsAffine W]
    (h : Z ⟶ W) [AlgebraicGeometry.Perfect h] (hle : (⊤ : Z.Opens) ≤ h ⁻¹ᵁ ⊤) :
    letI : Algebra Γ(W, ⊤) Γ(Z, ⊤) := (h.appLE ⊤ ⊤ hle).hom.toAlgebra
    ∃ c d : ℤ, HasTorAmplitudeCanonical Γ(W, ⊤)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(W, ⊤)) 0).obj
        ((ModuleCat.restrictScalars (algebraMap Γ(W, ⊤) Γ(Z, ⊤))).obj
          (ModuleCat.of Γ(Z, ⊤) Γ(Z, ⊤)))) c d := by
  let : Algebra Γ(W, ⊤) Γ(Z, ⊤) := (h.appLE ⊤ ⊤ hle).hom.toAlgebra
  have : Algebra.Perfect Γ(W, ⊤) Γ(Z, ⊤) := RingHom.perfect_algebraMap.mp
    (HasRingHomProperty.appLE @Perfect h ‹_› ⟨⊤, isAffineOpen_top W⟩ ⟨⊤, isAffineOpen_top Z⟩
      hle)
  let D := canonicalCertifiedDerivedTensoring Γ(W, ⊤)
  obtain ⟨c, d, hcd⟩ :=
    Algebra.Perfect.moduleHasFiniteTorDimension (B := Γ(Z, ⊤)) D.comparison D.isLeftDerived
  exact ⟨c, d, (hasTorAmplitudeIn_canonicalCertified_iff Γ(W, ⊤) _ c d).mp hcd⟩

/-! ### The derived direct image along a perfect morphism of affine schemes -/

/-- **Finite Tor dimension of `Rh_*B`** for a perfect morphism `h : Z ⟶ W` of affine schemes and an
object `B` of `D(𝒪_Z)` with quasi-coherent cohomology and finite Tor dimension.  See also
[Stacks, Tag 08EV] and [SGA 5, III, 6.3]. -/
theorem hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine
    {Z W : Scheme.{u}} [IsAffine Z] [IsAffine W] (h : Z ⟶ W) [AlgebraicGeometry.Perfect h]
    (B : DerivedCategory Z.Modules)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Z.Modules i).obj B).IsQuasicoherent)
    (hTor : HasFiniteTorDimension Z.toRingedSpace B) :
    HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward h).obj B) := by
  have hle : (⊤ : Z.Opens) ≤ h ⁻¹ᵁ ⊤ := by simp
  have hAtor : HasFiniteTorDimension (Spec Γ(Z, ⊤)).toRingedSpace
      ((Scheme.Modules.restrictFunctor Z.isoSpec.inv).mapDerivedCategory.obj B) := by
    obtain ⟨a, b, hab⟩ := hTor
    exact ⟨a, b, (hasTorAmplitude_restrictFunctor_iso_iff Z.isoSpec.symm B a b).2 hab⟩
  obtain ⟨a, b, hab⟩ := hasFiniteTorDimension_schemeDerivedPushforward_specMap
    (h.appLE ⊤ ⊤ hle) (exists_hasTorAmplitudeCanonical_appLE_top h hle) _
    (exists_tildeComplex_iso Γ(Z, ⊤) _
      (isQuasicoherent_homology_restrictFunctor_mapDerivedCategory Z.isoSpec.inv hqc)) hAtor
  exact ⟨a, b, (hasTorAmplitude_restrictFunctor_iso_iff W.isoSpec.symm _ a b).1
    (HasTorAmplitude.of_iso (X := (Spec Γ(W, ⊤)).toRingedSpace) hab
      (schemeDerivedPushforwardRestrictOpenIso h W.isoSpec.inv (Spec.map (h.appLE ⊤ ⊤ hle))
        Z.isoSpec.inv (isPullback_isoSpec h hle) B))⟩

end AlgebraicGeometry

end
