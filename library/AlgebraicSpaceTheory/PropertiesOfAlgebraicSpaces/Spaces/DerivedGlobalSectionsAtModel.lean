/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedGlobalSectionsAtModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelianSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGlobalSections
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# Derived global sections on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.derivedModuleGlobalSectionsSmallEtaleAtModel`: the functor $R\Gamma(X, -)
  \colon D(X) \to D(\Gamma(X, \mathcal O_X))$ for any model of $D(X)$.
-/

attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

universe w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The derived global sections $R\Gamma(X, -) \colon D(X) \to D(\Gamma(X, \mathcal O_X))$ of an
algebraic space, for any model of $D(X)$. -/
abbrev derivedModuleGlobalSectionsSmallEtaleAtModel (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)
    [@HasDerivedCategory.{w} (Modules.{u, u} B S hS F hF) _
      (modulesAbelianSmallEtale B S hS F hF)] :
    letI := modulesAbelianSmallEtale B S hS F hF
    letI := isGrothendieckAbelian_modules B S hS F hF
    DerivedCategory (Modules.{u, u} B S hS F hF) ⥤
      DerivedCategory (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS F hF)) :=
  letI := modulesAbelianSmallEtale B S hS F hF
  letI := isGrothendieckAbelian_modules B S hS F hF
  ((moduleGlobalSectionsSmallEtale.{u, u} B S hS F hF).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ))

end AlgebraicGeometry.Space
