/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/LocallyFree/Field.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge

/-!
# Finite locally free modules over a field

A module over a field is finite locally free of rank `r` if and only if it has dimension `r`.

## References

* [Stacks Project, Tag 00NW](https://stacks.math.columbia.edu/tag/00NW)
-/

@[expose] public section

universe u

namespace Module

/-- A module over a field that is finite locally free of rank `r` is finite dimensional of dimension
`r`. -/
theorem IsFiniteLocallyFreeOfRank.finite_and_finrank_eq {K M : Type u} [Field K]
    [AddCommGroup M] [Module K M] {r : ℕ} (h : Module.IsFiniteLocallyFreeOfRank K M r) :
    Module.Finite K M ∧ Module.finrank K M = r := by
  obtain ⟨ι, f, hspan, hbasis⟩ := h
  refine ⟨.of_localizationSpan (Set.range f) hspan ?_, ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact .of_basis (hbasis i).some
  · obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
      by_contra h
      push Not at h
      exact top_ne_bot (hspan.symm.trans (Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h i)))
    have hp : Submonoid.powers (f i) ≤ nonZeroDivisors K :=
      powers_le_nonZeroDivisors_of_noZeroDivisors hi
    have : Nontrivial (Localization.Away (f i)) :=
      (IsLocalization.injective (Localization.Away (f i)) hp).nontrivial
    rw [← IsLocalizedModule.finrank_eq (Submonoid.powers (f i))
        (LocalizedModule.mkLinearMap (.powers (f i)) M) hp,
      ← IsLocalization.finrank_eq (Localization.Away (f i)) (Submonoid.powers (f i)) hp]
    simpa using Module.finrank_eq_card_basis (hbasis i).some

/-- A vector space of finite dimension `r` is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_finrank_eq {K M : Type u} [Field K] [AddCommGroup M]
    [Module K M] [Module.Finite K M] {r : ℕ} (h : Module.finrank K M = r) :
    Module.IsFiniteLocallyFreeOfRank K M r := by
  refine ⟨PUnit.{u + 1}, fun _ ↦ 1, ?_, fun _ ↦ ⟨?_⟩⟩
  · rw [show Set.range (fun _ : PUnit.{u + 1} ↦ (1 : K)) = {1} from Set.range_const,
      Ideal.span_singleton_one]
  · exact (Module.finBasisOfFinrankEq K M h).ofIsLocalizedModule
      (Localization.Away (1 : K)) (Submonoid.powers (1 : K))
      (LocalizedModule.mkLinearMap (Submonoid.powers (1 : K)) M)

end Module
