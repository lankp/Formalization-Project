/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineDerivedPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedSectionsLocality
public import Preliminaries.CohomologyOfSheaves.AffineOpenLocalization
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Complexes with quasi-coherent cohomology on an affine open

Let `X` be a scheme, `E` an object of `D(𝒪_X)` with quasi-coherent cohomology and `U` an affine
open. Then `E|_U` is the object associated with `RΓ(Spec Γ(X, U), E|_U)`.

## Main definitions

* `AlgebraicGeometry.IsAffineOpen.derivedRestrictSpec`
* `AlgebraicGeometry.IsAffineOpen.derivedSectionsSpec`

## Main results

* `AlgebraicGeometry.IsAffineOpen.nonempty_iso_derivedTilde_derivedSectionsSpec`

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

section Quasicoherent

variable {X Y : Scheme.{u}}

/-- Let `F` be an exact functor from `𝒪_X`-modules to `𝒪_Y`-modules that preserves quasi-coherence.
If `E` has quasi-coherent cohomology, then so has `F(E)`. -/
public theorem isQuasicoherent_homology_mapDerivedCategory (F : X.Modules ⥤ Y.Modules)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M : X.Modules, M.IsQuasicoherent → (F.obj M).IsQuasicoherent)
    {E : DerivedCategory X.Modules}
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      (F.mapDerivedCategory.obj E)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F i).app E).symm
    (hF _ (hE i))

/-- Restriction along an open immersion preserves quasi-coherent cohomology. -/
public theorem isQuasicoherent_homology_restrictFunctor_mapDerivedCategory (g : Y ⟶ X)
    [IsOpenImmersion g] {E : DerivedCategory X.Modules}
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj E)).IsQuasicoherent :=
  isQuasicoherent_homology_mapDerivedCategory (Scheme.Modules.restrictFunctor g)
    (fun _ _ ↦ inferInstance) hE i

end Quasicoherent

namespace IsAffineOpen

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (E : DerivedCategory X.Modules)

/-- The restriction of `E` to an affine open `U`, as an object on `Spec Γ(X, U)`. -/
public abbrev derivedRestrictSpec : DerivedCategory (Spec Γ(X, U)).Modules :=
  (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory.obj
    ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E)

/-- The derived global sections `RΓ(Spec Γ(X, U), E|_U)` over `Γ(X, U)`, for an affine open `U`. -/
public abbrev derivedSectionsSpec : DerivedCategory (ModuleCat.{u} Γ(X, U)) :=
  (derivedGlobalSectionsOver (𝟙 (Spec Γ(X, U)))).obj (hU.derivedRestrictSpec E)

/-- If `E` has quasi-coherent cohomology, then so has `E|_U` on `Spec Γ(X, U)`. -/
public theorem isQuasicoherent_homology_derivedRestrictSpec
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Spec Γ(X, U)).Modules i).obj
      (hU.derivedRestrictSpec E)).IsQuasicoherent :=
  isQuasicoherent_homology_restrictFunctor_mapDerivedCategory hU.isoSpec.inv
    (isQuasicoherent_homology_restrictFunctor_mapDerivedCategory U.ι hE) i

/-- Let `E` have quasi-coherent cohomology and `U` be an affine open. Then `E|_U` is isomorphic to
the object associated with `RΓ(Spec Γ(X, U), E|_U)`. -/
public theorem nonempty_iso_derivedTilde_derivedSectionsSpec
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) :
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E ≅
      (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
        ((tilde.functor Γ(X, U)).mapDerivedCategory.obj (hU.derivedSectionsSpec E))) := by
  have hcounit := isIso_derivedTildeGlobalSectionsAdjunction_counit_app Γ(X, U)
    ⟨hU.derivedRestrictSpec E, hU.isQuasicoherent_homology_derivedRestrictSpec E hE⟩
  have etilde : (tilde.functor Γ(X, U)).mapDerivedCategory.obj (hU.derivedSectionsSpec E) ≅
      hU.derivedRestrictSpec E :=
    ((derivedTildeCompι Γ(X, U)).app (hU.derivedSectionsSpec E)).symm ≪≫ @asIso _ _ _ _ _ hcounit
  have ecancel : (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
      (hU.derivedRestrictSpec E) ≅
      (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E :=
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _
      (Scheme.Modules.restrictFunctorCompPushforwardIso hU.isoSpec.inv)).app _ ≪≫
      (DCAG.Homology.mapDerivedCategoryIdIso (C₁ := (U.toScheme).Modules)).app _
  exact ⟨ecancel.symm ≪≫
    (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.mapIso etilde.symm⟩

end IsAffineOpen

end AlgebraicGeometry

end
