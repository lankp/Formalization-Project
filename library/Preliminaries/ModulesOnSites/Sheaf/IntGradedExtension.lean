/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IntGradedExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Families of submodules indexed by the integers

## Main definitions

* `DCAG.IntGraded.extend`: the extension by zero to `ℤ` of a family of submodules indexed by `ℕ`.
-/

@[expose] public section

universe u v

namespace DCAG.IntGraded

variable {R : Type u} [Semiring R] {A : Type v} [AddCommMonoid A] [Module R A]

/-- The family `P` of submodules, indexed by `ℕ`, read as a family indexed by `ℤ` that is the
zero submodule in every negative degree. -/
def extend (P : ℕ → Submodule R A) : ℤ → Submodule R A
  | (n : ℕ) => P n
  | .negSucc _ => ⊥

/-- In a nonnegative degree `n`, the extension of `P` is `P n`. -/
@[simp]
theorem extend_natCast (P : ℕ → Submodule R A) (n : ℕ) : extend P (n : ℤ) = P n := rfl

/-- The extension is the zero submodule in a negative degree. -/
theorem extend_eq_bot_of_neg (P : ℕ → Submodule R A) {n : ℤ} (hn : n < 0) : extend P n = ⊥ := by
  obtain k | k := n
  · exact absurd hn (not_lt.2 (Int.natCast_nonneg k))
  · rfl

/-- An element of the extension in a negative degree is zero. -/
theorem eq_zero_of_mem_extend_of_neg (P : ℕ → Submodule R A) {n : ℤ} (hn : n < 0) {x : A}
    (hx : x ∈ extend P n) : x = 0 :=
  (Submodule.mem_bot R).1 (extend_eq_bot_of_neg P hn ▸ hx)

end DCAG.IntGraded

end
