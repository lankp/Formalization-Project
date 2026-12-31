/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatUntensoredBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpen
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SheafyTraceGlobalHom
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme

/-!
# Modules placed in degree zero

## Main definitions

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.pullbackComplexSingleIso`: pullback commutes
  with placing a module in degree zero.

## Main results

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isQuasicoherent_homology_singleFunctor`: a
  quasi-coherent module placed in degree zero has quasi-coherent cohomology.
* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isQuasicoherent_homology_of_iso`:
  quasi-coherence of the cohomology is invariant under isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)
open DCAG.Cohomology.DerivedPullbackTensor (pullbackComplex)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open AlgebraicGeometry.ProperFlatBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

/-- A quasi-coherent module placed in degree zero has quasi-coherent cohomology sheaves. -/
theorem isQuasicoherent_homology_singleFunctor {X : Scheme.{u}} (M : X.Modules)
    (hM : M.IsQuasicoherent) (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)).IsQuasicoherent := by
  by_cases hn : n = 0
  · subst hn
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M).symm hM
  · exact DCAG.Duality.isQuasicoherent_of_isZero _
      (Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj M hn)

/-- Quasi-coherence of the cohomology sheaves is invariant under isomorphism in the derived
category. -/
theorem isQuasicoherent_homology_of_iso {X : Scheme.{u}} {A B : DerivedCategory X.Modules}
    (e : A ≅ B) (h : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj B).IsQuasicoherent)
    (n : ℤ) : ((DerivedCategory.homologyFunctor X.Modules n).obj A).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules n).mapIso e).symm (h n)

/-- The termwise pullback of a module placed in degree zero is its pullback placed in degree zero.
-/
def pullbackComplexSingleIso {X X' : Scheme.{u}} (g' : X' ⟶ X) (M : X.Modules) :
    (DerivedCategory.Q (C := X'.Modules)).obj
        ((pullbackComplex g'.toLRSHom.toShHom).obj (singleDegreeComplex M)) ≅
      (DerivedCategory.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback g').obj M) :=
  DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (DCAG.KFlat.modulePullback g'.toLRSHom.toShHom) (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X'.Modules 0).app _).symm

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
