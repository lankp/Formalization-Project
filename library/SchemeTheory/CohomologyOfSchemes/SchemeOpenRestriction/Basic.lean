/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/SchemeOpenRestriction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.CohomologyOverAnOpenSubset
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.InverseSection.TensorPowerSection
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections

/-!
# Cohomology over an open and homomorphisms

Let `U` be an open of a scheme `X`.  The cohomology `Hᵖ(U, F)` depends only on the restriction of
`F` to `U`.  So a homomorphism that is an isomorphism on `U` induces an isomorphism of `Hᵖ(U, -)`.

## Main definitions

* `hfunctorRestrictNatIso`: the isomorphism of `Hᵖ(U, F)` with the cohomology of `F|_U`.

## Main results

* `isIso_hfunctor_map_of_isIso_restrict`, `isIso_hfunctor_map_of_isIso_app`,
  `isIso_hfunctor_map_of_bijective_app`: isomorphisms on cohomology.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01E1, 01E3, 09NE
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace DCAG.Cohomology.SchemeOpenRestriction

/-- The isomorphism of `Hᵖ(U, F)` with `Hᵖ` of the restriction of `F` to the open subscheme `U`,
natural in `F`. -/
noncomputable def hfunctorRestrictNatIso (X : Scheme.{u}) (U : X.Opens) (p : ℕ) :
    Hfunctor X.ringCatSheaf U p ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Hfunctor (U : Scheme).ringCatSheaf ⊤ p := by
  rw [DCAG.AlgebraicGeometry.SchemeHigherDirectImage.restrictFunctor_eq_moduleRestriction]
  exact SheafedSpace.cohomologyIsoRestriction
    (asRingSheafedSpace X.toRingedSpace) U p

/-- A homomorphism whose restriction to `U` is an isomorphism induces an isomorphism on the
cohomology over `U`. -/
theorem isIso_hfunctor_map_of_isIso_restrict {X : Scheme.{u}} (U : X.Opens) (p : ℕ)
    {F G : X.Modules} (φ : F ⟶ G)
    (h : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)) :
    IsIso ((Hfunctor X.ringCatSheaf U p).map φ) :=
  (NatIso.isIso_map_iff (hfunctorRestrictNatIso X U p) φ).mpr <| by
    have : IsIso (C := SheafOfModules.{u} (U : Scheme).ringCatSheaf)
        ((Scheme.Modules.restrictFunctor U.ι).map φ) := h
    exact (Hfunctor (U : Scheme).ringCatSheaf ⊤ p).map_isIso _

/-- A homomorphism that is an isomorphism on the sections over every open in `U` induces an
isomorphism on the cohomology over `U`. -/
theorem isIso_hfunctor_map_of_isIso_app {X : Scheme.{u}} (U : X.Opens) (p : ℕ)
    {F G : X.Modules} (φ : F ⟶ G)
    (h : ∀ W : X.Opens, W ≤ U → IsIso (φ.app W)) :
    IsIso ((Hfunctor X.ringCatSheaf U p).map φ) :=
  isIso_hfunctor_map_of_isIso_restrict U p φ
    ((DCAG.ClosedCoverGlue.isIso_restrict_iff_over φ U).mpr
      ((DCAG.ClosedCoverGlue.isIso_over_iff_app φ U).mpr h))

/-- A homomorphism that is bijective on the sections over every open in `U` induces an isomorphism
on the cohomology over `U`. -/
theorem isIso_hfunctor_map_of_bijective_app {X : Scheme.{u}} (U : X.Opens) (p : ℕ)
    {F G : X.Modules} (φ : F ⟶ G)
    (h : ∀ W : X.Opens, W ≤ U →
      Function.Bijective fun t : F.val.obj (op W) ↦ φ.val.app (op W) t) :
    IsIso ((Hfunctor X.ringCatSheaf U p).map φ) := by
  refine isIso_hfunctor_map_of_isIso_app U p φ fun W hW ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h W hW

end DCAG.Cohomology.SchemeOpenRestriction
