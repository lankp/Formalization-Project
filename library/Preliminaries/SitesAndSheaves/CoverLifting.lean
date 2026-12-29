/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CoverLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf pullback along a cocontinuous functor

Let `u : C ⥤ D` be a functor between sites `(C, J)` and `(D, K)`.

Mathlib already has the *pushforward* `u.sheafPushforwardCocontinuous`, which for
cocontinuous `u` is Stacks' `{}_s u : Sh(C) ⥤ Sh(D)`, obtained from the right Kan
extension `u.op.ran`. Mathlib's `Mathlib/CategoryTheory/Sites/CoverLifting.lean` leaves
as an explicit `TODO` both the construction of the left adjoint of that pushforward,
Stacks' `g^{-1} : G ↦ (u^p G)^#`, and the comparison of that left adjoint with plain
restriction when `u` is also continuous. This file supplies both, together with the
exactness statement, and the formulas available when `u` has a right adjoint.

## Main declarations

* `CategoryTheory.Functor.preservesLimits_sheafPushforwardContinuous`,
  `preservesColimits_sheafPushforwardContinuous` (Stacks 00XR (3)): `g^{-1}` commutes
  with arbitrary limits and colimits.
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

/-- **Stacks 00XR (3)**, colimits. `g^{-1}` commutes with arbitrary colimits: by
Mathlib's `sheafAdjunctionCocontinuous` it is a left adjoint, its right adjoint being
`{}_s u = u.sheafPushforwardCocontinuous`. -/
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

/-- **Stacks 00XR (2).** `g^{-1}` has a left adjoint `g_! = (u_p\ )^#`.

The left adjoint is Mathlib's `sheafPullbackConstruction.sheafPullback`, which is
literally `(u_p\ )^#`: the left Kan extension `u.op.lan = u_p` followed by
sheafification. -/
@[stacks 00XR "(2)",
  sga "4 III 1.3" "1)",
  sga "4 IV 4.9.1" "left adjoint f^s ⊣ f_s",
  sga "4 IV 4.7.4" "sufficiency: F_! exists",
  sga "4 IV 4.6.1" "left adjoint f_!",
  sga "4 IV 4.7" "f̃_! ⊣ f̃^*", sga "4 III 5.3" "more general"]
noncomputable def sheafAdjunctionLowerShriek :
    sheafPullbackConstruction.sheafPullback u A J K ⊣ u.sheafPushforwardContinuous A J K :=
  sheafPullbackConstruction.sheafAdjunctionContinuous u A J K

/-- **Stacks 00XR (3)**, limits. `g^{-1}` commutes with arbitrary limits: it is a right
adjoint, its left adjoint being `g_! = (u_p\ )^#`. -/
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
