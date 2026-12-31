/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import Preliminaries.CohomologyOnSites.Sites.Modules.FlatMorphisms.PushforwardInjective
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme

/-!
# The pullback map on cohomology along a flat affine morphism

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`.  Global sections on `X` and `Y` are
modules over `Γ(X, 𝒪_X)` and `Γ(Y, 𝒪_Y)`, compared along the ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.

## Main definitions

* `globalSectionsRingHomSite`: the ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.
* `globalSectionsRestrictScalars`: restriction of scalars along it.
* `globalSectionsPushforwardIsoSite`: `Γ(Y, f_* −) ≅ Γ(X, −)`, over `Γ(Y, 𝒪_Y)`.
* `derivedGlobalSectionsPushforwardIso`: `R^i Γ(Y, f_* −) ≅ R^i Γ(X, −)`, over `Γ(Y, 𝒪_Y)`.
* `cohomologyPushforwardIsoOfIsFlatOfIsAffineHom`: `H^i(X, 𝓕) ≅ H^i(Y, f_*𝓕)` over `Γ(Y, 𝒪_Y)`, for
  a flat affine `f` and a quasi-coherent `𝓕`.
* `cohomologyPullbackMap`: the map `H^i(Y, 𝓖) ⟶ H^i(X, f^*𝓖)`.

## Main results

* `preservesInjectiveObjects_modulePushforward_of_isFlat`: the direct image along a flat morphism
  preserves injective modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03LU, 0730, 0732, 0733, 073E, 073K
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The direct image along a flat morphism `f : X ⟶ Y` of algebraic spaces carries injective
`𝒪_X`-modules to injective `𝒪_Y`-modules. -/
@[stacks 0730 "for a flat morphism of algebraic spaces, on the small étale ringed topoi"]
theorem preservesInjectiveObjects_modulePushforward_of_isFlat (f : X ⟶ Y)
    (hf : IsFlat B S hS f.hom) :
    (modulePushforward B S hS f).PreservesInjectiveObjects := by
  rw [← pushforwardModules_eq_modulePushforward B S hS f]
  exact ⟨fun {Z} hZ ↦ @RingedToposHom.pushforwardModules_injective _ _ _ _ _
    (smallEtaleRingedToposHom B S hS f)
    ((isFlat_iff_smallEtaleRingedToposHom_isFlat B S hS f).1 hf) Z hZ⟩

/-- The ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)` of a morphism `f : X ⟶ Y` of algebraic spaces. -/
def globalSectionsRingHomSite (f : X ⟶ Y) :
    RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj →+*
      RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj :=
  globalSectionsRingHom (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposModulesHom B S hS f)

/-- Restriction of scalars along the ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)` attached to `f`. -/
abbrev globalSectionsRestrictScalars (f : X ⟶ Y) :
    ModuleCat.{u + 1} (RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj) ⥤
      ModuleCat.{u + 1} (RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj) :=
  ModuleCat.restrictScalars (globalSectionsRingHomSite B S hS f)

/-- Restriction of scalars along the ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)` preserves homology. -/
instance preservesHomology_globalSectionsRestrictScalars (f : X ⟶ Y) :
    (globalSectionsRestrictScalars B S hS f).PreservesHomology where
  preservesKernels _ := inferInstance
  preservesCokernels _ := inferInstance

/-- `Γ(Y, f_* −) ≅ Γ(X, −)` over `Γ(Y, 𝒪_Y)`, for a morphism `f : X ⟶ Y` of algebraic spaces. -/
def globalSectionsPushforwardIsoSite (f : X ⟶ Y) :
    modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) ≅
      globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
        globalSectionsRestrictScalars B S hS f :=
  Functor.isoWhiskerRight (modulePushforwardIso B S hS f).symm _ ≪≫
    globalSectionsPushforwardIso (smallEtaleRingedToposModulesHom B S hS f)

/-- `R^i Γ(Y, f_* −) ≅ R^i Γ(X, −)` over `Γ(Y, 𝒪_Y)`, for a morphism `f : X ⟶ Y` of algebraic
spaces. -/
def derivedGlobalSectionsPushforwardIso (f : X ⟶ Y) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    ((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived i ≅
      (globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i ⋙
        globalSectionsRestrictScalars B S hS f) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  Functor.rightDerivedIsoOfNatIso (globalSectionsPushforwardIsoSite B S hS f) i ≪≫
    @Functor.rightDerivedCompIso _ _ _ _ _ _ _ _ _ _
      (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) _
      (globalSectionsRestrictScalars B S hS f) _ _ i

/-- For a flat affine `f : X ⟶ Y` and a quasi-coherent `𝒪_X`-module `𝓕`, `H^i(X, 𝓕) ≅ H^i(Y, f_*𝓕)`
as `Γ(Y, 𝒪_Y)`-modules. -/
@[stacks 0733 "part (1), for a flat affine morphism of algebraic spaces"]
def cohomologyPushforwardIsoOfIsFlatOfIsAffineHom (f : X ⟶ Y) (haff : IsAffineHom B S hS f.hom)
    (_hflat : IsFlat B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    ((globalSectionsRestrictScalars B S hS f).obj
        (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i).obj F) ≅
      ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived i).obj
        ((modulePushforward B S hS f).obj F)) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  ((derivedGlobalSectionsPushforwardIso B S hS f i).app F).symm ≪≫
    cohomologyCollapseIsoOfIsAffineHom B S hS f haff F hF i

/-- For a flat affine `f : X ⟶ Y` and a quasi-coherent `𝒪_Y`-module `𝓖`, the `Γ(Y, 𝒪_Y)`-linear map
`H^i(Y, 𝓖) ⟶ H^i(X, f^*𝓖)`: the unit `𝓖 ⟶ f_*f^*𝓖` followed by `H^i(Y, f_*f^*𝓖) ≅ H^i(X, f^*𝓖)`. -/
def cohomologyPullbackMap (f : X ⟶ Y) (haff : IsAffineHom B S hS f.hom)
    (hflat : IsFlat B S hS f.hom) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (hG : G.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived i).obj G ⟶
      (globalSectionsRestrictScalars B S hS f).obj
        (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i).obj
          ((modulePullback B S hS f).obj G))) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  ((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived i).map
      ((modulePullbackAdjunction B S hS f).unit.app G) ≫
    (cohomologyPushforwardIsoOfIsFlatOfIsAffineHom B S hS f haff hflat
      ((modulePullback B S hS f).obj G)
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G hG) i).inv

/-- The value of `cohomologyPullbackMap`. -/
theorem cohomologyPullbackMap_eq (f : X ⟶ Y) (haff : IsAffineHom B S hS f.hom)
    (hflat : IsFlat B S hS f.hom) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (hG : G.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    cohomologyPullbackMap B S hS f haff hflat G hG i =
      ((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived i).map
          ((modulePullbackAdjunction B S hS f).unit.app G) ≫
        (cohomologyPushforwardIsoOfIsFlatOfIsAffineHom B S hS f haff hflat
          ((modulePullback B S hS f).obj G)
          (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G hG) i).inv :=
  rfl

end AlgebraicGeometry.Space

end

end
