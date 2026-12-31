/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/AffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import SchemeTheory.Schemes.InternalHomTilde.Basic

/-!
# Modules that a power of an ideal sheaf annihilates

## Main results

* `DCAG.Coherent.idealPowerMultiple_le_kernelSubmodule`: a morphism to a module that `I ^ n`
  annihilates is zero on `I ^ n M`.

## References

* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsModuleRingCatSheaf

/-- The `Γ(X, U)`-module of sections of `M`, for the functor `SheafOfModules.evaluation`. -/
local instance moduleEvaluationΓ {X : Scheme.{u}} (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    Module (X.presheaf.obj U) ((SheafOfModules.evaluation X.ringCatSheaf U).obj M) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj U) (M.val.obj U))

/-- The sections of `M` on `V`, with scalars restricted to `Γ(X, U)`, are a `Γ(X, V)`-module. -/
local instance moduleRestrictScalarsSections {X : Scheme.{u}} (M : X.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    Module (X.presheaf.obj V)
      ((ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj (M.val.obj V)) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj V)
    ((ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj (M.val.obj V)))

attribute [local instance] DCAG.Algebraization.sectionsSMulCommClassΓ

/-- Let `f : M ⟶ N` be a morphism such that `I ^ n` annihilates `N`. Then `I ^ n M` is in the kernel
of `f`. -/
theorem idealPowerMultiple_le_kernelSubmodule {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.affineOpens, I.ideal U ^ n •
      (⊤ : Submodule Γ(X, U) Γ(N, U)) = ⊥) :
    DCAG.Algebraization.idealPowerMultiple I n M ≤ DCAG.Algebraization.kernelSubmodule f := by
  apply (DCAG.Algebraization.idealPowerMultiple_le_iff _ _ _ _).mpr
  intro U
  apply Submodule.smul_le.mpr
  intro a ha x _
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj]
  change f.app U.1 (a • x) = 0
  rw [Scheme.Modules.Hom.app_smul]
  simpa only [h U, Submodule.mem_bot] using
    Submodule.smul_mem_smul ha (Submodule.mem_top (x := f.app U.1 x))

end DCAG.Coherent
