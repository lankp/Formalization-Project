/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealProductPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The product of two sheaves of ideals lies in its factors

## Main results

* `DCAG.Sites.idealSmul_le_left`: $IK \subseteq I$ for sheaves of ideals on a ringed site.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe w v₁ u₁ u

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{u}}

/-- For sheaves of ideals $I$ and $K$ on a ringed site, $IK \subseteq I$. -/
theorem idealSmul_le_left (I K : IdealSubsheaf O) : idealSmul I K ≤ I := by
  refine DCAG.SheafOfModules.sheafifySubmodule_le (presheafIdealSmul_le I ?_)
  intro X a ha m _
  have key : ∀ c d : O.obj.obj X, c ∈ sectionIdeal I X → c * d ∈ sectionIdeal I X :=
    fun _ d hc ↦ (sectionIdeal I X).mul_mem_right d hc
  exact key a m ha

end DCAG.Sites
