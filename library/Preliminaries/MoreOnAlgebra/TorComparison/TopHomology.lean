/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/TopHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.MoreOnAlgebra.TorComparison.Determinant

/-!
# The top term of the Koszul complex

The top exterior power of `Rⁿ` is free of rank one with the generator `e₁ ∧ ⋯ ∧ eₙ`. On it the
contraction by a functional `φ` satisfies `y ∧ (φ ⌟ x) = φ(y) x`.

## Main definitions

* `Koszul.topEquiv`: the isomorphism of the top exterior power with `R` that sends `e₁ ∧ ⋯ ∧ eₙ`
  to `1`.

## Main results

* `Koszul.ι_mul_contraction_of_mem_top`: the identity above.

## References

* [Stacks Project, Tag 0623](https://stacks.math.columbia.edu/tag/0623)
* [Stacks Project, Tag 0BWC](https://stacks.math.columbia.edu/tag/0BWC)
-/

@[expose] public noncomputable section

open scoped ExteriorAlgebra

universe u

namespace Koszul

/-- For `x` in the top exterior power of `Rⁿ`, a functional `φ` and `y ∈ Rⁿ`,
`y ∧ (φ ⌟ x) = φ(y) x`. -/
theorem ι_mul_contraction_of_mem_top {R : Type u} [CommRing R] {n : ℕ}
    (φ : Module.Dual R (Fin n → R)) (y : Fin n → R)
    {x : ExteriorAlgebra R (Fin n → R)} (hx : x ∈ ⋀[R]^n (Fin n → R)) :
    ExteriorAlgebra.ι R y * Koszul.contraction φ x = φ y • x := by
  have hzero : ExteriorAlgebra.ι R y * x = 0 := by
    have hsub : Subsingleton (⋀[R]^(n + 1) (Fin n → R)) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt
        (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)).span_eq (n + 1) (by simp)
    have := ExteriorAlgebra.gradedAlgebra R (Fin n → R)
    have hmem : ExteriorAlgebra.ι R y * x ∈ ⋀[R]^(1 + n) (Fin n → R) :=
      SetLike.mul_mem_graded (Koszul.ι_mem_one y) hx
    rw [Nat.add_comm 1 n] at hmem
    have : (⟨ExteriorAlgebra.ι R y * x, hmem⟩ : ⋀[R]^(n + 1) (Fin n → R)) = 0 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have hc := CliffordAlgebra.contractLeft_ι_mul φ y x
  rw [hzero, map_zero] at hc
  rw [eq_comm, ← sub_eq_zero, ← hc]

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The generator `e₁ ∧ ⋯ ∧ eₙ` of the top exterior power of `Rⁿ`. -/
def topGen (R : Type u) [CommRing R] (n : ℕ) : ⋀[R]^n (Fin n → R) :=
  exteriorPower.ιMulti R n (Pi.basisFun R (Fin n))

/-- The index of the basis element of the top exterior power of `Rⁿ`. -/
def topIndex (n : ℕ) : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩

/-- The coordinate of `e₁ ∧ ⋯ ∧ eₙ` is `1`. -/
theorem ιMultiDual_topGen :
    exteriorPower.ιMultiDual R n (Pi.basisFun R (Fin n)) (topIndex n) (topGen R n) = 1 := by
  rw [topGen, exteriorPower.ιMultiDual_top_ιMulti, Module.Basis.det_self]

/-- The isomorphism of the top exterior power of `Rⁿ` with `R` that sends `e₁ ∧ ⋯ ∧ eₙ` to `1`. -/
def topEquiv (R : Type u) [CommRing R] (n : ℕ) : (⋀[R]^n (Fin n → R)) ≃ₗ[R] R :=
  LinearEquiv.ofBijective
    (exteriorPower.ιMultiDual R n (Pi.basisFun R (Fin n)) (topIndex n))
    ⟨exteriorPower.ιMultiDual_top_injective (Pi.basisFun R (Fin n)) (topIndex n),
      fun c ↦ ⟨c • topGen R n, by rw [map_smul, ιMultiDual_topGen, smul_eq_mul, mul_one]⟩⟩

/-- The isomorphism `topEquiv` sends `e₁ ∧ ⋯ ∧ eₙ` to `1`. -/
@[simp]
theorem topEquiv_topGen : topEquiv R n (topGen R n) = 1 :=
  ιMultiDual_topGen

/-- Every `x` in the top exterior power of `Rⁿ` is `topEquiv R n x • (e₁ ∧ ⋯ ∧ eₙ)`. -/
theorem eq_smul_topGen (x : ⋀[R]^n (Fin n → R)) : x = topEquiv R n x • topGen R n := by
  apply (topEquiv R n).injective
  rw [map_smul, topEquiv_topGen, smul_eq_mul, mul_one]

end Koszul
