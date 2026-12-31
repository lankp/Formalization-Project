/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingModelSliceSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedSheafHomSliceModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic

/-!
# Dualizing complexes on the slice site of an affine open

Modules on an open `U` of a scheme are modules on the open subscheme and modules on the slice site
over `U`.  This file states the local condition for a dualizing complex with the restriction to the
slice site.

## Main results

* `DCAG.Duality.exists_isDualizingComplex_iso_overFunctor_of_hasDualizingModelOn`: the statement on
  one affine open.
* `DCAG.Duality.exists_isDualizingComplex_iso_overFunctor_of_isDualizingComplex`: the statement for
  a dualizing complex.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Duality

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (U : X.Opens)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)]

/-- If `K` is given by a dualizing complex on the affine open `U`, the restriction of `K` to the
slice site over `U`, transported to the open subscheme, is the complex of sheaves of a dualizing
complex over `Γ(X, U)`. -/
theorem exists_isDualizingComplex_iso_overFunctor_of_hasDualizingModelOn
    (K : DerivedCategory X.Modules) (hU : IsAffineOpen U)
    (h : HasDualizingModelOn K U hU) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)),
      Dualizing.IsDualizingComplex ω ∧
        Nonempty (((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj
            ((SheafOfModules.overFunctor.{u} X.ringCatSheaf U).mapDerivedCategory.obj K) ≅
          (tilde.functor Γ(X, U) ⋙
            Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω) := by
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  exact ⟨ω, hω, ⟨(DCAG.SheafOfModules.derivedOverFunctorEquiv U).app K ≪≫ e⟩⟩

/-- For a dualizing complex `K` and an affine open `U`, the restriction of `K` to the slice site
over `U`, transported to the open subscheme, is the complex of sheaves of a dualizing complex over
`Γ(X, U)`. -/
theorem exists_isDualizingComplex_iso_overFunctor_of_isDualizingComplex
    (K : DerivedCategory X.Modules) (hU : IsAffineOpen U)
    (hK : IsDualizingComplex K) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)),
      Dualizing.IsDualizingComplex ω ∧
        Nonempty (((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj
            ((SheafOfModules.overFunctor.{u} X.ringCatSheaf U).mapDerivedCategory.obj K) ≅
          (tilde.functor Γ(X, U) ⋙
            Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω) :=
  exists_isDualizingComplex_iso_overFunctor_of_hasDualizingModelOn U K hU (hK U hU)

end DCAG.Duality
