/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/AdicQuotientDerivedLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent

/-!
# Sections of `F / I ^ n F` on affine opens

## Main results

* `DCAG.Algebraization.cokernel_π_idealPowerMultiple_app_eq_zero_iff`: the kernel of `F ⟶ F / I ^ n
  F` on sections over an affine open.

## References

* [Stacks Project, Tag 0A0K](https://stacks.math.columbia.edu/tag/0A0K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization


/-- The category of `𝒪_X`-modules has enough injectives. -/
noncomputable local instance modulesEnoughInjectives (X : Scheme.{u}) :
    EnoughInjectives X.Modules := by
  let _ : IsGrothendieckAbelian.{u} X.Modules := inferInstance
  exact IsGrothendieckAbelian.enoughInjectives

/-- The derived category of `𝒪_X`-modules. -/
noncomputable local instance modulesHasDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard _

/-- A section of a quasi-coherent module `F` on an affine open `U` is zero in `F / I ^ n F` if and
only if it lies in `I(U) ^ n F(U)`. -/
lemma cokernel_π_idealPowerMultiple_app_eq_zero_iff {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (F : X.Modules) [F.IsQuasicoherent] (U : X.affineOpens)
    (s : Γ(F, U)) :
    (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι).app U.1 s = 0 ↔
      s ∈ I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(F, U)) := by
  rw [← idealPowerMultiple_toSubmodule_obj_affine I n F U]
  conv_rhs => rw [← kernelSubmodule_cokernel_π_ι (idealPowerMultiple I n F),
    kernelSubmodule_toSubmodule_obj]
  exact Iff.rfl

end DCAG.Algebraization
