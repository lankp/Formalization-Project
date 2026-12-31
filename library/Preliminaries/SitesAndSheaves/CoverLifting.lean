/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CoverLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Limits and colimits of sheaves along a cocontinuous functor

Let `u : C ⥤ D` be a continuous functor of sites. Restriction along `u` commutes with colimits of
sheaves if `u` is also cocontinuous, and with limits if left Kan extensions along `u` exist.

## Main definitions

* `CategoryTheory.Functor.sheafAdjunctionLowerShriek`: the left Kan extension along `u`, followed
  by sheafification, is left adjoint to the restriction.

## Main results

* `CategoryTheory.Functor.preservesColimits_sheafPushforwardContinuous`: the restriction commutes
  with colimits.
* `CategoryTheory.Functor.preservesLimits_sheafPushforwardContinuous`: the restriction commutes
  with limits.

## References

* [Stacks Project, Tag 00XR](https://stacks.math.columbia.edu/tag/00XR)
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits Opposite

universe v₁ v₂ w w' u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
variable (A : Type w) [Category.{w'} A]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

section ContinuousCocontinuous

variable [u.IsCocontinuous J K] [u.IsContinuous J K] [HasWeakSheafify J A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]

/-- If `u` is continuous and cocontinuous, then the restriction of sheaves along `u` commutes with
colimits. -/
@[stacks 00XR "(3)",
  sga "4 III 2.6" "u* commutes w/ colimits",
  sga "4 III 2.3" "continuous u; colimits", sga "4 IV 4.6.1" "f^* commutes with colim"]
instance preservesColimits_sheafPushforwardContinuous :
    PreservesColimits (u.sheafPushforwardContinuous A J K) :=
  (u.sheafAdjunctionCocontinuous A J K).leftAdjoint_preservesColimits

end ContinuousCocontinuous

section LeftAdjointOfPullback

variable [u.IsContinuous J K] [HasWeakSheafify K A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]

/-- The functor `g_!`, the left Kan extension along `u` followed by sheafification, is left adjoint
to the restriction of sheaves along `u`. -/
@[stacks 00XR "(2)",
  sga "4 III 1.3" "1)",
  sga "4 IV 4.9.1" "left adjoint f^s ⊣ f_s",
  sga "4 IV 4.7.4" "sufficiency: F_! exists",
  sga "4 IV 4.6.1" "left adjoint f_!",
  sga "4 IV 4.7" "f̃_! ⊣ f̃^*", sga "4 III 5.3" "more general"]
noncomputable def sheafAdjunctionLowerShriek :
    sheafPullbackConstruction.sheafPullback u A J K ⊣ u.sheafPushforwardContinuous A J K :=
  sheafPullbackConstruction.sheafAdjunctionContinuous u A J K

/-- The restriction of sheaves along `u` commutes with limits, if left Kan extensions along `u`
exist. -/
@[stacks 00XR "(3)",
  sga "4 III 2.6" "u* commutes w/ limits",
  sga "4 IV 4.6.1" "f^* commutes with lim",
  sga "4 IV 4.7" "f also continuous",
  sga "4 IV 3.1.2" "special case"]
instance preservesLimits_sheafPushforwardContinuous :
    PreservesLimits (u.sheafPushforwardContinuous A J K) :=
  (u.sheafAdjunctionLowerShriek A J K).rightAdjoint_preservesLimits

end LeftAdjointOfPullback

end CategoryTheory.Functor
