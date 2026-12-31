/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteEquivalenceTransportCommRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport

/-!
# Sheaves of commutative rings along an equivalence of sites
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C}

/-- The direct image of a sheaf of commutative rings along an equivalence of categories that is
continuous. -/
abbrev reindexCommRingGeneral (J' : GrothendieckTopology C') (e : C' ≌ C)
    [e.functor.IsContinuous J' J] (O : Sheaf J CommRingCat.{w}) : Sheaf J' CommRingCat.{w} :=
  (e.functor.sheafPushforwardContinuous CommRingCat.{w} J' J).obj O

end DCAG.SheafOfModules
