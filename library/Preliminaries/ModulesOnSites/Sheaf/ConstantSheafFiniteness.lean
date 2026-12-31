/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ConstantSheafFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.SitesAndSheaves.Sheafification.LocalRepresentatives

/-!
# Finiteness of constant sheaves of modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.SheafOfModules.Constant

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section FinitePresentation

variable {R : Type w} [Ring R]
variable [HasWeakSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The coproduct of `I` copies of `R` in `ModuleCat R`, for a finite type `I`, is the standard
finite free module `I → R`. -/
noncomputable def coprodIsoPi (I : Type w) [Fintype I] [DecidableEq I] :
    (∐ (fun _ : I ↦ ModuleCat.of R R)) ≅ ModuleCat.of R (I → R) :=
  ModuleCat.coprodIsoDirectSum _ ≪≫
    (DirectSum.linearEquivFunOnFintype R I (fun _ ↦ R)).toModuleIso

end FinitePresentation

end DCAG.SheafOfModules.Constant
