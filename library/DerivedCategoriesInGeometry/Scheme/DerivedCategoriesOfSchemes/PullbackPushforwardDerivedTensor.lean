/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PullbackPushforwardDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaInvertibility
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# Quasi-coherent sheaves placed in one degree

The cohomology sheaves of a quasi-coherent sheaf placed in one degree are quasi-coherent.

## Main results

* `DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isQuasicoherent_homology_singleFunctor_obj`:
  this statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPullback)
open DCAG.Cohomology.DerivedProjectionFormula (projectionFormulaMap singleUnit)

open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open RingedSpaceModuleAdjunction (modulePushforward)

universe u

namespace DCAG.AlgebraicGeometry.AffinePushforwardTExactness

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- The cohomology sheaves of a quasi-coherent sheaf placed in degree `n` are quasi-coherent. -/
theorem isQuasicoherent_homology_singleFunctor_obj (n : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (hM : M.IsQuasicoherent)
    (k : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) k).obj
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj M)).IsQuasicoherent := by
  have hP : (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).ContainsZero :=
    containsZero_isQuasicoherent X
  by_cases hk : k = n
  · subst hk
    exact (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) k).app M).symm hM
  · refine (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_isZero ?_
    exact (((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) k).app
        ((CochainComplex.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj M)).isZero_iff).2
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n M k hk)

end DCAG.AlgebraicGeometry.AffinePushforwardTExactness

end
