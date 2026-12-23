/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.HomologyIso
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.OddVariableSequence
import StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableDifferential
import StacksFrontier.RingTheory.DividedPowers.TateResolution.UniversalProperty

/-!
# An exterior variable killing a cycle of degree zero

Let $A$ be a differential graded algebra and $z$ an element of degree $0$, hence a cycle.  The
algebra $A\langle y \mid \partial y = z\rangle$ obtained by adjoining an exterior variable of degree
$1$ is a differential graded algebra, and a homomorphism of graded rings $A \to B$ extends to
$A\langle y\rangle \to B\langle y\rangle$.

## Main definitions

* `DividedPowers.TateResolution.adjoinOneMap`: the map
  $A\langle y\rangle \to B\langle y\rangle$ induced by a map $A \to B$.

## Main results

* `DividedPowers.TateResolution.isDifferentialGradedAlgebra_adjoinOne`: the algebra
  $A\langle y \mid \partial y = z\rangle$ is a differential graded algebra.
* `DividedPowers.TateResolution.adjoinOneMap_mem_grade`: the map preserves the degrees.

## Implementation notes

The algebra $A\langle y\rangle$ is AxiomMath's `OddVariableExtension`, with its
`oddExtensionDifferential` (Stacks, Tag 09PM).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.

## Tags

exterior variable, differential graded algebra
-/

namespace DividedPowers.TateResolution

open OddVariableExtension

variable {Q R A B : Type*} [CommRing Q] [CommRing R] [Ring A] [Algebra Q A] [Ring B] [Algebra R B]
  (𝒜 : ℕ → Submodule Q A) [GradedAlgebra 𝒜] (dA : A →ₗ[Q] A)
  [IsDifferentialGradedAlgebra 𝒜 dA]
  (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (dB : B →ₗ[R] B)
  [IsDifferentialGradedAlgebra ℬ dB]

/-! ### The algebra with one more variable, in coefficients -/

section Coefficients

/-- For `z` of degree `0`, $A\langle y \mid \partial y = z\rangle$ is a differential graded algebra.
-/
theorem isDifferentialGradedAlgebra_adjoinOne [IsStrictlyGradedComm 𝒜] {z : A} (hz : z ∈ 𝒜 0) :
    IsDifferentialGradedAlgebra (grade 𝒜 1) (oddExtensionDifferential 𝒜 dA 1 z) :=
  oddExtensionDifferential_isDGA 𝒜 dA 1 one_pos odd_one z hz
    (IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hz)

/-- The piece of degree `n` of $A\langle y\rangle$: the elements $a + b y$ with `a` of degree `n`
and `b` of degree `n - 1`, zero for `n = 0`. -/
theorem mem_grade_one_iff {n : ℕ} {y : OddVariableExtension 𝒜 1} :
    y ∈ grade 𝒜 1 n ↔ (coefficients 𝒜 1 y).1 ∈ 𝒜 n ∧ (coefficients 𝒜 1 y).2 ∈ shiftGrade 𝒜 1 n :=
  mem_grade_coefficients_iff 𝒜 1 n y

end Coefficients

variable {𝒜 dA ℬ dB} {θ : A →+* B} {z : A}

/-! ### The functoriality of $A\langle y\rangle$ -/

/-- A ring map that preserves the degrees commutes with the sign $a \mapsto (-1)^{k|a|} a$. -/
theorem map_signRingHom (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) (k : ℕ) (a : A) :
    θ (signRingHom 𝒜 k a) = signRingHom ℬ k (θ a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous n a =>
    rw [signRingHom_of_mem 𝒜 k n a.2, signRingHom_of_mem ℬ k n (hθ n a a.2)]
    obtain h | h := Nat.even_or_odd (k * n) <;> simp [h.neg_one_pow]

/-- The map $A\langle y\rangle \to B\langle y\rangle$, $a + b y \mapsto \theta(a) + \theta(b) y$,
induced by a map $\theta : A \to B$ that preserves the degrees. -/
def adjoinOneMap (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) :
    OddVariableExtension 𝒜 1 →+* OddVariableExtension ℬ 1 where
  toFun y := (coefficients ℬ 1).symm (θ (coefficients 𝒜 1 y).1, θ (coefficients 𝒜 1 y).2)
  map_one' := by
    rw [LinearEquiv.symm_apply_eq]
    exact Prod.ext (map_one θ) (map_zero θ)
  map_mul' x y := by
    rw [LinearEquiv.symm_apply_eq]
    simp only [coefficients_mul, LinearEquiv.apply_symm_apply, map_add, map_mul]
    exact Prod.ext rfl (congrArg (_ + ·) (congrArg (_ * ·) (map_signRingHom hθ 1 _)))
  map_zero' := by simp
  map_add' x y := by
    apply (coefficients ℬ 1).injective
    simp

/-- The coefficients of the image of $a + b y$ are $\theta(a)$ and $\theta(b)$. -/
@[simp]
theorem coefficients_adjoinOneMap (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n)
    (y : OddVariableExtension 𝒜 1) :
    coefficients ℬ 1 (adjoinOneMap hθ y) =
      (θ (coefficients 𝒜 1 y).1, θ (coefficients 𝒜 1 y).2) :=
  LinearEquiv.apply_symm_apply _ _

/-- The map $A\langle y\rangle \to B\langle y\rangle$ extends $\theta$. -/
@[simp]
theorem adjoinOneMap_inclusion (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) (a : A) :
    adjoinOneMap hθ (inclusion 𝒜 1 a) = inclusion ℬ 1 (θ a) := by
  apply (coefficients ℬ 1).injective
  rw [coefficients_adjoinOneMap, coefficients_inclusion, coefficients_inclusion, map_zero]

/-- The map $A\langle y\rangle \to B\langle y\rangle$ sends the variable to the variable. -/
@[simp]
theorem adjoinOneMap_generator (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) :
    adjoinOneMap hθ (generator 𝒜 1) = generator ℬ 1 := by
  apply (coefficients ℬ 1).injective
  rw [coefficients_adjoinOneMap, coefficients_generator, coefficients_generator, map_zero, map_one]

/-- The map $A\langle y\rangle \to B\langle y\rangle$ preserves the degrees. -/
theorem adjoinOneMap_mem_grade (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) {n : ℕ}
    {y : OddVariableExtension 𝒜 1} (hy : y ∈ grade 𝒜 1 n) :
    adjoinOneMap hθ y ∈ grade ℬ 1 n := by
  rw [mem_grade_one_iff] at hy ⊢
  rw [coefficients_adjoinOneMap]
  refine ⟨hθ n _ hy.1, ?_⟩
  cases n with
  | zero =>
    have := hy.2
    rw [shiftGrade_of_lt 𝒜 1 one_pos, Submodule.mem_bot] at this
    rw [this, map_zero]
    exact zero_mem _
  | succ n =>
    exact (mem_shiftGrade_iff_of_eq_add rfl).mpr
      (hθ n _ ((mem_shiftGrade_iff_of_eq_add rfl).mp hy.2))

end DividedPowers.TateResolution
