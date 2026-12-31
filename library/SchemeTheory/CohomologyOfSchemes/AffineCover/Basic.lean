/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap

/-!
# Vanishing of the derived functors of sections over an affine open

## Main results

* `isZero_rightDerived_evaluation_of_isAffineOpen`: the higher derived functors of the sections over
  an affine open vanish on quasi-coherent modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Cohomology.CechAffineCover

variable (X : Scheme.{u})

/-- Let `F` be quasi-coherent and `V` an affine open.  The higher derived functors of the module of
sections over `V` vanish on `F`. -/
theorem isZero_rightDerived_evaluation_of_isAffineOpen (F : X.Modules) [F.IsQuasicoherent]
    (V : X.Opens) (hV : IsAffineOpen V) (n : ℕ) (hn : 0 < n) :
    IsZero (((_root_.SheafOfModules.evaluation X.ringCatSheaf (op V)).rightDerived n).obj F) :=
  (DCAG.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    X.ringCatSheaf V n F).mpr (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F V hV n hn)

end DCAG.Cohomology.CechAffineCover
