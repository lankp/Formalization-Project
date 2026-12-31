/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CohomologyLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.ConnectedComponents
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive

/-!
# Cohomology of a scheme over a base ring is linear over that ring

## Main definitions

* `DCAG.Cohomology.AffineBase.baseSectionsAlgebra`: `Γ(X, ⊤)` is an `R`-algebra for `X` over
  `Spec R`.

## Main results

* `DCAG.Cohomology.AffineBase.linear_rightDerived_moduleGlobalSections`: cohomology is `R`-linear.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

namespace DCAG.Cohomology.AffineBase

variable (R : Type u) [CommRing R] (X : Over (Spec (.of R)))

/-- The functions on a scheme over `Spec R` form an `R`-algebra. -/
@[instance_reducible]
noncomputable def baseSectionsAlgebra : Algebra R Γ(X.left, ⊤) :=
  RingHom.toAlgebra (AlgebraicGeometry.baseRingToSections R X (op ⊤))

attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

/-- Global sections of sheaves of modules on a scheme over `Spec R` are `R`-linear. -/
theorem linear_moduleGlobalSections :
    letI := AlgebraicGeometry.modulesLinear R X
    letI := baseSectionsAlgebra R X
    Functor.Linear R (moduleGlobalSections X.left) := by
  rw [Functor.linear_iff]
  intro M r
  have key : (moduleGlobalSections X.left).map (r • 𝟙 M) =
      ModuleCat.ofHom (LinearMap.lsmul Γ(X.left, ⊤)
        ((moduleGlobalSections X.left).obj M) (algebraMap R Γ(X.left, ⊤) r)) := by
    apply ModuleCat.hom_ext
    rfl
  rw [key, ModuleCat.lsmul_eq_smul_id]
  ext; rfl

/-- Cohomology of sheaves of modules on a scheme over `Spec R` is `R`-linear. -/
theorem linear_rightDerived_moduleGlobalSections (d : ℕ) :
    letI := AlgebraicGeometry.modulesLinear R X
    letI := baseSectionsAlgebra R X
    Functor.Linear R ((moduleGlobalSections X.left).rightDerived d) := by
  let := AlgebraicGeometry.modulesLinear R X
  let := baseSectionsAlgebra R X
  have := linear_moduleGlobalSections R X
  infer_instance

end DCAG.Cohomology.AffineBase
