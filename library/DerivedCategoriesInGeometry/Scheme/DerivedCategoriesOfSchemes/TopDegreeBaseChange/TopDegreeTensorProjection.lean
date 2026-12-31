/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeTensorProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardBounds
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.HigherDegree.ComplementSheafCohomology
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.CohomologyAboveADegree

/-!
# A quasi-coherent module in degree zero

For a quasi-coherent sheaf of modules `M` on a scheme, the object `M[0]` of the derived category has
quasi-coherent cohomology sheaves.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.isDQCoh_singleFunctor`: the statement.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DerivedCategory CategoryTheory.Pretriangulated

universe u d

noncomputable section

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A module placed in degree `0` has quasi-coherent cohomology sheaves as soon as the module is
quasi-coherent. -/
theorem isDQCoh_singleFunctor {Z : Scheme.{u}} (M : Z.Modules) (hM : M.IsQuasicoherent) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Z.toRingedSpace)
      ((singleFunctor Z.Modules 0).obj M) := by
  intro i
  have hP := AlgebraicGeometry.containsZero_isQuasicoherent Z
  change ((homologyFunctor Z.Modules i).obj ((singleFunctor Z.Modules 0).obj M)).IsQuasicoherent
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_isZero
      (DerivedCategory.isZero_of_isGE ((singleFunctor Z.Modules 0).obj M) 0 i hi)
  · exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_isZero
      (DerivedCategory.isZero_of_isLE ((singleFunctor Z.Modules 0).obj M) 0 i hi)

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
