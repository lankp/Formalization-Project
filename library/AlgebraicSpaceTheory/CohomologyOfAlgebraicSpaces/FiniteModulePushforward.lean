/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FinitePushforwardExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedIntegralPushforwardEpi
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteriaRepresentable03ZQ
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallToposPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPreservesEpi
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty

/-!
# The direct image of modules along a finite morphism is exact

For a finite morphism of algebraic spaces the direct image of modules, which is always left exact,
is also right exact.

## Main results

* `AlgebraicGeometry.Space.preservesFiniteColimits_modulePushforward_of_isFinite`: the direct image
  of modules along a finite morphism of algebraic spaces is right exact.

## References

* [Stacks Project, Tag 0A4K](https://stacks.math.columbia.edu/tag/0A4K)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] isContinuous_smallBaseChange
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The direct image of sheaves of sets along a finite morphism of algebraic spaces preserves
epimorphisms.  This is `Space.smallEtalePushforward_preservesEpimorphisms_of_isFinite` (Stacks
0A4K), which AxiomMath states for sheaves of sets one universe higher: raising the universe of the
values of a sheaf changes nothing about local surjectivity. -/
theorem preservesEpimorphisms_smallEtaleDirectImage_of_isFinite (f : X ⟶ Y)
    (hf : IsFinite B S hS f.hom) : (smallEtaleDirectImage B S hS f).PreservesEpimorphisms := by
  have hrep : yoneda.relativelyRepresentable f.hom :=
    relativelyRepresentable_of_isFinite B S hS X.property.isSheaf Y.property.isSheaf hf
  let JX := SmallEtale.topology B S hS X.1
  let JY := SmallEtale.topology B S hS Y.1
  let R := smallBaseChange B S hS f hrep
  have := smallEtalePushforward_preservesEpimorphisms_of_isFinite B S hS f hf
  have := smallBaseChange_isMorphismOfSites B S hS f hrep
  have : (R.sheafPushforwardContinuous (Type (u + 1)) JY JX).PreservesEpimorphisms :=
    .of_iso (smallToposMorphismPushforwardRepresentable B S hS f hrep)
  have : (R.sheafPushforwardContinuous (Type u) JY JX).PreservesEpimorphisms := by
    refine ⟨fun {M N} α hα ↦ ?_⟩
    let U := sheafCompose JX uliftFunctor.{u + 1, u}
    have : Sheaf.IsLocallySurjective α := (Sheaf.isLocallySurjective_iff_epi α).2 hα
    have : Sheaf.IsLocallySurjective (U.map α) :=
      Presheaf.isLocallySurjective_whiskerRight_typeUliftFunctor _ α.hom
    have h : Epi ((R.sheafPushforwardContinuous (Type (u + 1)) JY JX).map (U.map α)) :=
      inferInstance
    have : Sheaf.IsLocallySurjective ((R.sheafPushforwardContinuous (Type u) JY JX).map α) :=
      Presheaf.isLocallySurjective_of_whiskerRight_typeUliftFunctor.{u, u + 1} _
        ((R.sheafPushforwardContinuous (Type u) JY JX).map α).hom
        ((Sheaf.isLocallySurjective_iff_epi _).2 h)
    infer_instance
  exact .of_iso (smallEtaleDirectImageIsoSheafPushforward B S hS f hrep).symm

/-- **Stacks 0A4K** for modules: the direct image of `𝒪`-modules along a finite morphism of
algebraic spaces preserves finite colimits.  Being a right adjoint, it is exact. -/
theorem preservesFiniteColimits_modulePushforward_of_isFinite (f : X ⟶ Y)
    (hf : IsFinite B S hS f.hom) : PreservesFiniteColimits (modulePushforward B S hS f) := by
  have hd := preservesEpimorphisms_smallEtaleDirectImage_of_isFinite B S hS f hf
  have : (modulePushforward B S hS f).PreservesEpimorphisms :=
    ⟨fun {M N} α hα ↦ by
      have := (epi_iff_epi_moduleSheafFunctor_map B S hS X α).1 hα
      rw [epi_iff_epi_moduleSheafFunctor_map, moduleSheafFunctor_map_modulePushforward_map]
      exact hd.preserves _⟩
  exact DCAG.SheafOfModules.LocalCokernel.finiteColimits_of_finiteLimits_epi _

end AlgebraicGeometry.Space
