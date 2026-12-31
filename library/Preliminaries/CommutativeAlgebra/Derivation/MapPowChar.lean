/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Derivation/MapPowChar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations and `p`-th powers

## Main results

* `Derivation.map_pow_char_eq_zero`: in characteristic `p`, a derivation sends `x ^ p` to `0`.
-/

@[expose] public section

/-- In characteristic `p` a derivation kills `p`-th powers: `D (x ^ p) = 0`. See also
[EGA, 0 21.1.5]. -/
lemma Derivation.map_pow_char_eq_zero {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M] (D : Derivation R A M) (p : ℕ)
    [CharP A p] (x : A) : D (x ^ p) = 0 := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]
