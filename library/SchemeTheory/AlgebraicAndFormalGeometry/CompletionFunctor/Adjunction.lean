/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
import Preliminaries.ModulesOnSites.IdealSubsheaf
import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison

/-!
# Morphisms to modules with `I ^ n N = 0`

## References

* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-- If `I ^ n N = 0`, then `I(U) ^ n` annihilates the sections of `N` on affine opens `U`. -/
theorem idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (N : X.Modules) (hN : idealPowerMultiple I n N = ⊥)
    (U : X.affineOpens) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(N, U)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hgen := (idealPowerMultiple_le_iff I n N (idealPowerMultiple I n N)).mp le_rfl U
  rw [hN] at hgen
  exact hgen.trans (le_of_eq (SheafOfModules.Submodule.bot_obj N (op U.1)))

/-- If `I ^ n N = 0`, then every morphism `M ⟶ N` is zero on `I ^ n M`. -/
theorem comp_eq_zero_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (hN : idealPowerMultiple I n N = ⊥) :
    ((idealPowerMultiple I n M).ι :
        ((idealPowerMultiple I n M).toSheafOfModules : X.Modules) ⟶ M) ≫ f =
      (0 : ((idealPowerMultiple I n M).toSheafOfModules : X.Modules) ⟶ _) := by
  have hker := DCAG.Coherent.idealPowerMultiple_le_kernelSubmodule I n f
    (idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot I n N hN)
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  have hx := hker (op V) x.property
  rwa [kernelSubmodule_toSubmodule_obj] at hx

end DCAG.Algebraization
