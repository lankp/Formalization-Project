/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Discharge

/-!
# The solution of the second-tier comparator for [LP26]

Each statement of `Preprints/Spaces/LP26.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Spaces/LP26.json`.
-/

namespace LP26

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{v} C]

/-- **Remark 5.1**, the "only if" direction, by
`RelativeFM.Spaces.Stacks.eventually_hom_shift_eq_zero_of_satisfiesPaperWA`. -/
theorem remark_5_1_only_if (h : SatisfiesPaperWA C) {G' : C} (hG'c : IsCompactAb G') :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
  RelativeFM.Spaces.Stacks.eventually_hom_shift_eq_zero_of_satisfiesPaperWA h hG'c

end

end LP26
