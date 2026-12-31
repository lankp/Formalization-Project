/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiberRank/ConstantStalkRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank

/-!
# Finite locally free modules of fibre rank `r` everywhere

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq`: such a module
  is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A finite locally free module with fibre rank `r` at every point is finite locally free of rank
`r`. -/
theorem isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq {X : Scheme.{u}}
    (F : X.Modules) [SheafOfModules.IsFiniteLocallyFree.{u, u, u} F] (r : ℕ)
    (hr : ∀ x : X, fiberRank F x = r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r := by
  have hres : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (F.restrict (⊤ : X.Opens).ι) r :=
    isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq F ⊤ r fun x _ ↦ hr x
  have htop : IsFiniteLocallyFreeOfRank F r :=
    isFiniteLocallyFreeOfRank_of_iSup_eq_top (ι := PUnit.{u + 1}) (fun _ ↦ (⊤ : X.Opens))
      (by simp) fun _ ↦ (isFiniteLocallyFreeOfRank_iff _ r).2 hres
  exact (isFiniteLocallyFreeOfRank_iff F r).1 htop

end AlgebraicGeometry.Scheme.Modules
