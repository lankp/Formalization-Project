/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexLocalShift
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingModuleInvertibleTwist
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor

/-!
# Dualizing complexes are locally unique up to a shift

## Main results

* `DCAG.Duality.isDualizingComplex_shiftQCoh`: a shift of a dualizing complex is one.
* `DCAG.Duality.exists_mem_pullbackQCoh_iso_shift`: two dualizing complexes on a Noetherian scheme
  are locally isomorphic up to a shift.

## Implementation notes

AxiomMath has the second statement for the derived category with large sets of morphisms
(`DCAG.Duality.exists_mem_derivedPullback_iso_shift_of_isDualizingComplex`).  It is carried over
to the locally small derived category along the equivalence of the two, which commutes with shifts
and with the restriction to an open subscheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A87, 0A7F, 0FNT.
-/

public section

open AlgebraicGeometry CategoryTheory DCAG.DerivedModel
open DCAG.Perfect (derivedEquivalence)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

/-- A shift of a dualizing complex is a dualizing complex
(AxiomMath's `DCAG.Duality.IsDualizingComplex.shift`). -/
theorem isDualizingComplex_shiftQCoh {W : Scheme.{u}} [IsLocallyNoetherian W]
    {ω : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj) (n : ℤ) :
    IsDualizingComplex (ω⟦n⟧).obj :=
  isDualizingComplex_of_iso (((ObjectProperty.ι _).commShiftIso n).app ω).symm (hω.shift n)

/-- The restriction to an open subscheme commutes with the equivalence of the locally small derived
category with the one with large sets of morphisms. -/
private noncomputable def modelEquivDerivedPullbackIso {V W : Scheme.{u}} (j : V ⟶ W)
    [IsOpenImmersion j] (K : DerivedCategory W.Modules) :
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing W.toRingedSpace))
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing V.toRingedSpace))
    (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback j.toLRSHom.toShHom).obj
        ((derivedEquivalence (Scheme.Modules.hasDerivedCategory W)
          (HasDerivedCategory.standard _)).functor.obj K) ≅
      (derivedEquivalence (Scheme.Modules.hasDerivedCategory V)
        (HasDerivedCategory.standard _)).functor.obj
        ((derivedPullback j).obj K) :=
  let hLS := Scheme.Modules.hasDerivedCategory
  (Scheme.Modules.derivedPullbackIsoMapDerivedCategoryRestrict j).app _ ≪≫
    (modelEquivCompMapDerivedCategoryIso (Scheme.Modules.restrictFunctor j) (hLS W)
      (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)).app K ≪≫
    ((mapDerivedCategoryCompModelEquivIso (Scheme.Modules.restrictFunctor j) (hLS W)
      (hLS _) (HasDerivedCategory.standard _)).app K).symm ≪≫
    (derivedEquivalence (hLS V) (HasDerivedCategory.standard V.Modules)).functor.mapIso
      ((derivedRestrictIsoDerivedPullback j).app K)

/-- Two dualizing complexes $\omega$ and $\omega'$ on a Noetherian scheme are locally isomorphic up
to a shift: every point has an open neighbourhood `V` with $\omega'|_V \cong \omega|_V[n]$ for an
integer `n` ([Stacks, Tags 0A7F and 0FNT], AxiomMath's
`DCAG.Duality.exists_mem_derivedPullback_iso_shift_of_isDualizingComplex`). -/
theorem exists_mem_pullbackQCoh_iso_shift {W : Scheme.{u}} [IsNoetherian W]
    {ω ω' : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (x : W) :
    ∃ V : W.Opens, x ∈ V ∧ ∃ n : ℤ,
      Nonempty ((pullbackQCoh V.ι).obj ω' ≅ ((pullbackQCoh V.ι).obj ω)⟦n⟧) := by
  obtain ⟨V, hxV, n, h⟩ := exists_mem_derivedPullback_iso_shift_of_isDualizingComplex _ _
    ((isDualizingComplex_modelEquiv_iff (Scheme.Modules.hasDerivedCategory W)
      (HasDerivedCategory.standard W.Modules) ω.obj).2 hω)
    ((isDualizingComplex_modelEquiv_iff (Scheme.Modules.hasDerivedCategory W)
      (HasDerivedCategory.standard W.Modules) ω'.obj).2 hω') x
  obtain ⟨e⟩ := h _ rfl
  refine ⟨V, hxV, n, ⟨?_⟩⟩
  let M := (derivedEquivalence (Scheme.Modules.hasDerivedCategory V.toScheme)
    (HasDerivedCategory.standard V.toScheme.Modules)).functor
  let : M.CommShift ℤ := inferInstanceAs
      ((derivedEquivalence (Scheme.Modules.hasDerivedCategory V.toScheme)
    (HasDerivedCategory.standard V.toScheme.Modules)).functor.CommShift ℤ)
  let _ := HasDerivedCategory.standard V.toScheme.Modules
  let a : M.obj ((derivedPullback V.ι).obj ω'.obj) ≅ (M.obj ((derivedPullback V.ι).obj ω.obj))⟦n⟧ :=
    (modelEquivDerivedPullbackIso V.ι ω'.obj).symm ≪≫ e ≪≫
      (shiftFunctor _ n).mapIso (modelEquivDerivedPullbackIso V.ι ω.obj)
  exact (ObjectProperty.ι _).preimageIso (M.preimageIso (a ≪≫ ((M.commShiftIso n).app _).symm) ≪≫
    (((ObjectProperty.ι _).commShiftIso n).app ((pullbackQCoh V.ι).obj ω)).symm)

end DCAG.Duality
