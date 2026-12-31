/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/PullbackAlongFactoringMono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of a monomorphism along a morphism that factors through it
-/

@[expose] public section

namespace CategoryTheory.Limits

/-- If a monomorphism `m` is a factor of `f`, the second projection of the pullback of `m` along
`f` is an isomorphism. -/
theorem isIso_pullback_snd_of_factors_through_mono {C : Type*} [Category C] {A B D : C}
    (m : A ⟶ D) (f : B ⟶ D) [Mono m] [HasPullback m f] (g : B ⟶ A) (hg : g ≫ m = f) :
    IsIso (pullback.snd m f) := by
  have hcond : g ≫ m = 𝟙 B ≫ f := by rw [hg, Category.id_comp]
  refine ⟨pullback.lift g (𝟙 B) hcond, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono m,
        Category.assoc, hg, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

end CategoryTheory.Limits

end
