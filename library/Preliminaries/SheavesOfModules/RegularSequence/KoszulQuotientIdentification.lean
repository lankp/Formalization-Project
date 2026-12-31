/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulQuotientIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Germs of finitely many sections

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.exists_common_germ_presheaf`: finitely many germs at a
  point are the germs of sections over one neighbourhood.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry

universe u v₁ u₁

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-- Finitely many germs at `x` are the germs of sections over one open neighbourhood of `x`. -/
theorem exists_common_germ_presheaf {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X)
    (x : X) {ι : Type*} (G : ι → F.stalk x) (t : Finset ι) :
    ∃ (U : Opens X) (hx : x ∈ U) (σ : ι → F.obj (op U)),
      ∀ i ∈ t, F.germ U x hx (σ i) = G i := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨⊤, trivial, fun _ ↦ 0, by simp⟩
  | insert i t hi ih =>
    obtain ⟨U₁, hx₁, σ₁, hσ₁⟩ := ih
    obtain ⟨U₂, hx₂, s₂, hs₂⟩ := F.exists_germ_eq (G i)
    refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩,
      Function.update (fun k ↦ F.map (homOfLE (inf_le_left (a := U₁) (b := U₂))).op (σ₁ k)) i
        (F.map (homOfLE (inf_le_right (a := U₁) (b := U₂))).op s₂), ?_⟩
    intro k hk
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      exact (F.germ_res_apply _ x _ s₂).trans hs₂
    · rw [Function.update_of_ne hki]
      exact (F.germ_res_apply _ x _ (σ₁ k)).trans (hσ₁ k (by simpa [hki] using hk))

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
