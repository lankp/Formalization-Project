/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Gluing

/-!
# The solution of the second-tier comparator for [LP26]

Each statement of `Preprints/Spaces/LP26.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Spaces/LP26.json`.
-/

namespace LP26

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open CategoryTheory CategoryTheory.Limits
universe v uZ uD uU
variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]
  [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]

/-- **Theorem 1.1**, by
`RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement`. -/
theorem thm_glueing_weak_approx (R : Recollement DZ D DU)
    (hZ : SatisfiesPaperWA DZ) (hU : SatisfiesPaperWA DU)
    (G' : D) (hG'c : IsCompactAb G') (hG'g : IsPaperGenerator G') :
    SatisfiesPaperWA D ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
  RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement R hZ hU G' hG'c
    hG'g

end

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
