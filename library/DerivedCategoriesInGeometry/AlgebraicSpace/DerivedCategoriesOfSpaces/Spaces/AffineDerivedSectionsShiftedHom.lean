/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedSectionsShiftedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.NoetherianAffineScheme
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePseudoCoherentSections

/-!
# Derived sections of a pseudo-coherent complex on an affine scheme

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_representedAffineDerivedSections`: over an affine
  scheme, the derived sections of a pseudo-coherent complex are pseudo-coherent.

## References

* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

variable (L : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
  (isAlgebraicSpace_yoneda B S hS U)))

/-- Let `U` be an affine scheme with ring of functions `R`, and `L` a pseudo-coherent
complex on the algebraic space `U`. Then `RΓ(L)` is `m`-pseudo-coherent over `R` for every `m`. -/
theorem isPseudoCoherentFrom_representedAffineDerivedSections
    (hpc : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent L) (m : ℤ) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((representedAffineDerivedSections B S hS U).obj L) m :=
  isPseudoCoherentFrom_representedAffineDerivedSections_obj B S hS U L
    (derivedCategoryB_of_isPseudoCoherent B S hS _ _ L hpc) m
    ((RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).1 hpc m)

end AlgebraicGeometry.Space

end
