/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cocontinuous/MorphismsOfTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module
public import Preliminaries.SitesAndSheaves.Continuous

/-!
# The pullback along a fully faithful functor of sites

## Main results

* `CategoryTheory.Functor.full_and_faithful_sheafPullback`: the pullback of sheaves along a
  continuous, cocontinuous and fully faithful functor is fully faithful.

## References

* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

universe v₁ v₂ w w' u₁ u₂

/-- If `u` is continuous, cocontinuous and fully faithful, then the pullback of sheaves along `u`
is fully faithful. -/
@[stacks 00XU "the last assertion",
  sga "4 III 2.6" "u ff ⇒ u_! ff",
  sga "4 I 5.14" "special case"]
theorem full_and_faithful_sheafPullback
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
    (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsCocontinuous J K] [u.IsContinuous J K] [u.Full] [u.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    (u.sheafPullback A J K).Full ∧ (u.sheafPullback A J K).Faithful :=
  have h : (u.sheafPullback A J K).FullyFaithful :=
    (u.sheafAdjunctionContinuous A J K).fullyFaithfulLOfIsIsoUnit
  ⟨h.full, h.faithful⟩

end CategoryTheory.Functor
