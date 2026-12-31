/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/LiftToComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Factoring an algebra map through an adic completion

Let `T` be complete along an ideal `J`. An algebra map `R → T` that carries `I` into `J` extends to
the `I`-adic completion of `R`, uniquely if `I` is finitely generated.

## Main results

* `IsAdicComplete.of_isNilpotent`: a ring is adically complete along a nilpotent ideal.
-/

@[expose] public noncomputable section

/-- A ring is adically complete along a nilpotent ideal: the filtration is eventually zero, so
every adic Cauchy sequence is eventually constant and only zero is infinitely divisible. -/
theorem IsAdicComplete.of_isNilpotent {R : Type*} [CommRing R] (I : Ideal R)
    (hI : IsNilpotent I) : IsAdicComplete I R := by
  obtain ⟨k, hk⟩ := hI
  have hbot : (I ^ k • (⊤ : Submodule R R)) = ⊥ := by
    rw [show I ^ k = ⊥ from le_antisymm hk.le bot_le]
    simp
  have hzero : ∀ {x y : R}, x ≡ y [SMOD (I ^ k • ⊤ : Submodule R R)] → x = y := by
    intro x y h
    rwa [hbot, SModEq.bot] at h
  have hh : IsHausdorff I R := ⟨fun x hx ↦ hzero (hx k)⟩
  have hp : IsPrecomplete I R := by
    refine ⟨fun f hf ↦ ⟨f k, fun n ↦ ?_⟩⟩
    rcases le_or_gt n k with hn | hn
    · exact hf hn
    · rw [hzero (hf hn.le)]
  exact ⟨⟩
