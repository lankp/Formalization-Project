/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/RestrictPullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Congruence of the restriction of modules along equal open immersions
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsOpenImmersion f] [IsOpenImmersion g]

/-- `restrictFunctorCongr` for a reflexive equality is the identity. -/
theorem restrictFunctorCongr_rfl (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctorCongr (rfl : f = f)).hom = 𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_)
  aesop

end DCAG.AlgebraicGeometry.ModuleLimits
