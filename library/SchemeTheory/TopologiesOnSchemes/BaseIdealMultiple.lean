/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BaseIdealMultiple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence

/-!
# The local closure of a submodule

Let `F` be a sheaf of modules on a site. The local closure of a submodule of the underlying presheaf
is the least subsheaf of modules that contains it.

## Main results

* `DCAG.SheafOfModules.le_localClosure`, `DCAG.SheafOfModules.localClosure_le`: the universal
  property.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u v w m

namespace DCAG.SheafOfModules

section LocalClosure

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {M : _root_.SheafOfModules.{m} R}

/-- A submodule of the underlying presheaf is contained in its local closure. -/
theorem le_localClosure (N : M.val.Submodule) : N ≤ (localClosure M N).toSubmodule :=
  fun U _ hx ↦ N.toSubfunctor.le_sheafify J U hx

/-- The local closure of `N` is contained in every subsheaf of modules that contains `N`. -/
theorem localClosure_le {N : M.val.Submodule} {P : M.Submodule} (h : N ≤ P.toSubmodule) :
    localClosure M N ≤ P := by
  intro U x hx
  exact P.isSheaf x (J.superset_covering (fun V f hf ↦ h (op V) hf) hx)

end LocalClosure

end DCAG.SheafOfModules

namespace AlgebraicGeometry.RingedSite

open PresheafOfModules DCAG.SheafOfModules

/-- The rings of sections of the structure sheaf of a ringed site are commutative, as rings over
which the sections of a sheaf of modules are modules. -/
instance ringSheaf_isMulCommutative (X : RingedSite.{u, v, w}) (U : X.Cᵒᵖ) :
    IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) :=
  inferInstanceAs (IsMulCommutative (X.O.obj.obj U))

end AlgebraicGeometry.RingedSite
