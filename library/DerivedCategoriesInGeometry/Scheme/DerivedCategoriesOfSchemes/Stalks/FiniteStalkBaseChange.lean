/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.TestModuleStalk
import Preliminaries.DerivedCategories.PseudoCoherentNakayamaModels
import Preliminaries.DerivedCategories.PseudoCoherentNoetherianModels
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional

/-!
# Finiteness of the derived extension of scalars of a stalk

Let `E` be an object of `D(W)` with bounded coherent cohomology on a locally Noetherian scheme
`W`, and `v` a point of `W`.  This file shows that the cohomology of `E_v ⊗ᴸ R` is finite over `R`
for every Noetherian ring `R` over `𝒪_{W,v}`: the stalk `E_v` is pseudo-coherent.

## Main results

* `AlgebraicGeometry.Scheme.finite_homology_derivedStalk`: the cohomology of `E_v` is finite.
* `AlgebraicGeometry.Scheme.finite_homology_derivedExtensionScalars_derivedStalk`: so is that of
  `E_v ⊗ᴸ R`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0650 and 066E.

## Tags

derived category, stalk, extension of scalars, pseudo-coherent
-/

public section

open CategoryTheory DerivedCategory CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} (v : W) {E : DerivedCategory W.Modules}

/-- The cohomology of the stalk of a complex with bounded coherent cohomology is finite over the
local ring. -/
theorem finite_homology_derivedStalk (hE : boundedCoherentDerived W E) (n : ℤ) :
    Module.Finite (W.presheaf.stalk v) ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj E)) :=
  have : Module.Finite (W.presheaf.stalk v)
      ((homologyFunctor W.Modules n ⋙ modulesStalkFunctor W v).obj E) :=
    finite_modulesStalk_of_isCoherent _ (hE.2 n) v
  Module.Finite.equiv
    (((modulesStalkFunctor W v).mapDerivedCategoryHomologyIso n).app E).symm.toLinearEquiv

/-- The cohomology of the derived extension of scalars of a derived stalk of a complex with bounded
coherent cohomology is finite. -/
theorem finite_homology_derivedExtensionScalars_derivedStalk [IsLocallyNoetherian W]
    (hE : boundedCoherentDerived W E) {R : Type u} [CommRing R] [IsNoetherianRing R]
    (ρ : W.presheaf.stalk v →+* R) (n : ℤ) :
    Module.Finite R ((homologyFunctor (ModuleCat.{u} R) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj
        ((derivedStalkFunctor v).obj E))) := by
  obtain ⟨b, hb⟩ := hE.1.2
  have h : DCAG.PseudoCoherence.IsPseudoCoherentIn ((derivedStalkFunctor v).obj E) :=
    DCAG.PseudoCoherence.isPseudoCoherentIn_of_boundedAbove_finite_homology _
      ⟨b, fun i hi ↦ ((modulesStalkFunctor W v).map_isZero (hb i hi)).of_iso
        (((modulesStalkFunctor W v).mapDerivedCategoryHomologyIso i).app E)⟩
      (finite_homology_derivedStalk v hE)
  exact ((DCAG.PseudoCoherence.isPseudoCoherentIn_iff_boundedAbove_finite_homology _).mp
    (h.totalDerivedExtensionScalars_obj (totalDerivedExtensionScalars.{u, u, u} ρ))).2 n

end AlgebraicGeometry.Scheme
