/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.ConnectedComponents
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpaceBaseChange.CechComparison
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Twist
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Extension of scalars along a faithfully flat ring map

Extension of scalars along a faithfully flat ring map preserves and reflects the zero module.

## Main results

* `DCAG.ProjectiveCohomology.isZero_extendScalars_iff`: the module `S ⊗[R] M` is zero if and only if
  `M` is. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.Cohomology.CechSheaf (SectionRing cechComplex)
open DCAG.AlgebraicGeometry.SectionsBaseChange (le_preimage_top)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DCAG.ProjectiveCohomology

/-- Restriction of scalars preserves and reflects the zero module. -/
theorem isZero_restrictScalars_iff {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (M : ModuleCat.{u} S) :
    IsZero ((ModuleCat.restrictScalars.{u} ψ).obj M) ↔ IsZero M :=
  ModuleCat.isZero_iff_subsingleton.trans (ModuleCat.isZero_iff_subsingleton (M := M)).symm

/-- Extension of scalars along a faithfully flat ring map preserves and reflects the zero module. -/
theorem isZero_extendScalars_iff {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (hff : ψ.FaithfullyFlat) (M : ModuleCat.{u} R) :
    IsZero ((ModuleCat.extendScalars.{u, u, u} ψ).obj M) ↔ IsZero M := by
  let _ := ψ.toAlgebra
  have : Module.FaithfullyFlat R S := hff
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R S

end DCAG.ProjectiveCohomology

end
