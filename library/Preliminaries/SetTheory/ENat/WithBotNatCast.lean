/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Data/ENat/WithBotNatCast.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Data.ENat.Basic

/-!
# Natural numbers in `WithBot ℕ∞`

## Main results

* `natCast_ne_top_withBot`: a natural number is not `⊤`.
* `eq_natCast_unbotD_toNat`: an element other than `⊥` and `⊤` is a natural number.
-/

@[expose] public section

/-- A natural number is not `⊤` in `WithBot ℕ∞`. -/
theorem natCast_ne_top_withBot (n : ℕ) : ((n : ℕ) : WithBot ℕ∞) ≠ ⊤ := fun hn ↦
  ENat.natCast_ne_top n (WithBot.coe_injective
    (hn : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞)))

/-- An element of `WithBot ℕ∞` other than `⊥` and `⊤` is a natural number. -/
theorem eq_natCast_unbotD_toNat {d : WithBot ℕ∞} (hbot : d ≠ ⊥) (htop : d ≠ ⊤) :
    d = ((d.unbotD 0).toNat : WithBot ℕ∞) := by
  cases d with
  | bot => exact (hbot rfl).elim
  | coe d =>
    have hd : d ≠ ⊤ := by simpa using htop
    simp only [WithBot.unbotD_coe]
    simpa using (congrArg (fun z : ℕ∞ ↦ (z : WithBot ℕ∞)) (ENat.natCast_toNat hd)).symm
