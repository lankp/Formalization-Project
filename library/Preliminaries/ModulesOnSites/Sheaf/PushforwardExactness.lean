/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The direct image of sheaves of modules is additive
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ w

namespace DCAG.SheafOfModules

section Epi

variable {C : Type u₁} [Category.{v₁} C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}} [u.IsContinuous J K]
  (φ : S ⟶ (u.sheafPushforwardContinuous RingCat.{w} J K).obj R)

/-- The direct image of sheaves of modules along a continuous functor is additive. -/
instance pushforward_additive : (_root_.SheafOfModules.pushforward.{w} φ).Additive where
  map_add := by intros; rfl

end Epi

end DCAG.SheafOfModules
