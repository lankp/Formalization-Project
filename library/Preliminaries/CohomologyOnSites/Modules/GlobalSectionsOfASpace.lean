/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/PowerTorsionGlobalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul

/-!
# Sections over the whole space as global scalars

The ring `GlobalSectionRing` of a sheaf of rings $\mathcal O$ on $X$ consists of the compatible
families of sections over all open subsets.  A section $f \in \mathcal O(X)$ defines the family
$(f|_W)_W$.

## Main definitions

* `DCAG.ExtensionByZero.globalScalar`, `DCAG.ExtensionByZero.globalScalarHom`: the map $f \mapsto
  (f|_W)_W$, and the ring homomorphism. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.SiteModules
open scoped IsMulCommutative

universe u

namespace DCAG.ExtensionByZero

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [∀ Y : (Opens X)ᵒᵖ, IsMulCommutative (O.obj.obj Y)]

/-- The family $(f|_W)_W$ of a section $f \in \mathcal O(X)$. -/
def globalScalar (f : O.obj.obj (op (⊤ : Opens X))) : GlobalSectionRing O :=
  ⟨(DCAG.SheafOfModules.terminalSection O ⊤ isTerminalTop f).val,
    (DCAG.SheafOfModules.terminalSection O ⊤ isTerminalTop f).property⟩

omit [∀ Y : (Opens X)ᵒᵖ, IsMulCommutative (O.obj.obj Y)] in
/-- The component of `globalScalar O f` over $W$ is $f|_W$. -/
@[simp]
theorem globalScalar_val (f : O.obj.obj (op (⊤ : Opens X))) (W : (Opens X)ᵒᵖ) :
    (globalScalar O f).val W = O.obj.map (isTerminalTop.from W.unop).op f := rfl

/-- The map $f \mapsto (f|_W)_W$, as a ring homomorphism. -/
def globalScalarHom : O.obj.obj (op (⊤ : Opens X)) →+* GlobalSectionRing O where
  toFun := globalScalar O
  map_one' := by ext W; exact map_one _
  map_mul' _ _ := by ext W; exact map_mul _ _ _
  map_zero' := by ext W; exact map_zero _
  map_add' _ _ := by ext W; exact map_add _ _ _

/-- The value of `globalScalarHom` at $f$ is `globalScalar O f`. -/
@[simp]
theorem globalScalarHom_apply (f : O.obj.obj (op (⊤ : Opens X))) :
    globalScalarHom O f = globalScalar O f := rfl

/-- The family of $f^k$ is the $k$-th power of the family of $f$. -/
@[simp]
theorem globalScalar_pow (f : O.obj.obj (op (⊤ : Opens X))) (k : ℕ) :
    globalScalar O (f ^ k) = globalScalar O f ^ k :=
  map_pow (globalScalarHom O) f k

end DCAG.ExtensionByZero

end
