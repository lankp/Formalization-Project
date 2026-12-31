/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Structure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Transport
import all Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Basic
import all Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.EvenPolynomial
import all Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Transport

/-!
# The divided power structure of the algebra with an even variable

Let $A$ be strictly graded-commutative with divided powers $\gamma$ on its positive even part, and
$T$ of even degree $d > 0$. Then $A\langle T \rangle$ has divided powers extending $\gamma$ with
$\gamma_n(T^{(i)}) = \frac{(ni)!}{n! (i!)^n} T^{(ni)}$.

## Main definitions

* `DividedPowers.TateResolution.evenVariableDividedPowerStructure`: the divided powers of
  $A\langle T \rangle$.

## Main results

* `DividedPowers.TateResolution.dpow_coeffEmbedding`: they extend $\gamma$.
* `DividedPowers.TateResolution.dpow_monomial_one`: the divided powers of $T^{(i)}$.

## References

* [Stacks Project, Tag 07H5](https://stacks.math.columbia.edu/tag/07H5)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

section Structure

open scoped BigOperators

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

open EvenVariableAlgebra

private theorem evenExtensionDpow_odd_monomial_product
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {r s i j n : ℕ} (hn : 1 < n) {a b : A}
    (ha : a ∈ 𝒜 (2 * r + 1)) (hb : b ∈ 𝒜 (2 * s + 1)) :
    evenExtensionDpow d hd γ n (monomial i a * monomial j b) = 0 := by
  have habPos : a * b ∈ positiveEvenPart 𝒜 := extensionOddProduct_mem 𝒜 ha hb
  rcases Nat.eq_zero_or_pos (i + j) with hij | hij
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
    rw [← coeffEmbedding_apply, ← coeffEmbedding_apply, ← map_mul,
      evenExtensionDpow_coeffEmbedding d hd γ n habPos, γ.dpow_mul_odd hn ha hb, map_zero]
  · have hpow : (a * b) ^ n = 0 :=
      pow_eq_zero_of_le hn ((pow_two (a * b)).trans (odd_mul_mul_same_left ha hb b))
    rw [monomial_mul_monomial, evenExtensionDpow_monomial d hd γ n (i + j) hij
      ((evenPart 𝒜).nsmul_mem (positiveEvenPart_le_evenPart 𝒜 habPos) _), smul_pow, hpow]
    simp

private theorem evenExtensionDpow_add_zero_of_products
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {u v : EvenVariableAlgebra A}
    (hu : u ∈ positiveEvenPart (grade 𝒜 d)) (hv : v ∈ positiveEvenPart (grade 𝒜 d))
    (hpu : ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n u = 0)
    (hpv : ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n v = 0)
    (huv : u * v = 0) (n : ℕ) (hn : 1 < n) :
    evenExtensionDpow d hd γ n (u + v) = 0 := by
  rw [evenExtensionDpow_of_mem d hd γ n ((positiveEvenPart _).add_mem hu hv)]
  exact congrArg Subtype.val (dividedPowers_dpow_add_eq_zero_of_mul_eq_zero
    (evenExtensionDividedPowers d hd γ) (a := ⟨u, positiveEvenPart_le_evenPart _ hu⟩)
    (b := ⟨v, positiveEvenPart_le_evenPart _ hv⟩) hu hv
    (fun m hm ↦ Subtype.ext ((evenExtensionDpow_of_mem d hd γ m hu).symm.trans (hpu m hm)))
    (fun m hm ↦ Subtype.ext ((evenExtensionDpow_of_mem d hd γ m hv).symm.trans (hpv m hm)))
    (Subtype.ext huv) n hn)

private theorem evenExtensionDpow_oddProduct_right_span
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {r s i : ℕ} {a : A} (ha : a ∈ 𝒜 (2 * r + 1))
    {y : EvenVariableAlgebra A} (hy : y ∈ grade 𝒜 d (2 * s + 1)) :
    ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n (monomial i a * y) = 0 := by
  refine homogeneous_induction_on (P := fun z ↦ ∀ n : ℕ, 1 < n →
    evenExtensionDpow d hd γ n (monomial i a * z) = 0) hy ?_ ?_ ?_
  · intro n hn
    rw [mul_zero, evenExtensionDpow_zero d hd γ (Nat.ne_zero_of_lt hn)]
  · intro j b hj hb n hn
    obtain ⟨q, hq, hbOdd⟩ := extensionOddCoeff_mem d s j hj hb
    exact evenExtensionDpow_odd_monomial_product d hd γ hn ha hbOdd
  · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ n hn
    obtain ⟨q, hq⟩ := Fact.out (p := Even d)
    have hmono : monomial i a ∈ grade 𝒜 d (2 * (r + i * q) + 1) := by
      rw [show 2 * (r + i * q) + 1 = 2 * r + 1 + i * d by rw [hq]; ring]
      exact monomial_mem_grade 𝒜 d i (2 * r + 1) ha
    rw [mul_add]
    exact evenExtensionDpow_add_zero_of_products d hd γ (extensionOddProduct_mem _ hmono hy₁)
      (extensionOddProduct_mem _ hmono hy₂) ih₁ ih₂ (odd_mul_mul_same_left hmono hy₁ y₂) n hn

private theorem evenExtensionDpow_oddProduct_zero
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {r s : ℕ} {x y : EvenVariableAlgebra A}
    (hx : x ∈ grade 𝒜 d (2 * r + 1)) (hy : y ∈ grade 𝒜 d (2 * s + 1)) :
    ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n (x * y) = 0 := by
  refine homogeneous_induction_on (P := fun z ↦ ∀ n : ℕ, 1 < n →
    evenExtensionDpow d hd γ n (z * y) = 0) hx ?_ ?_ ?_
  · intro m hm
    rw [zero_mul, evenExtensionDpow_zero d hd γ (Nat.ne_zero_of_lt hm)]
  · intro i a hi ha
    obtain ⟨q, hq, haOdd⟩ := extensionOddCoeff_mem d r i hi ha
    exact evenExtensionDpow_oddProduct_right_span d hd γ haOdd hy
  · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂ m hm
    rw [add_mul]
    exact evenExtensionDpow_add_zero_of_products d hd γ (extensionOddProduct_mem _ hx₁ hy)
      (extensionOddProduct_mem _ hx₂ hy) ih₁ ih₂ (odd_mul_mul_same_right x₁ hy hx₂) m hm

private theorem evenExtensionDpow_mem (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {n : ℕ} (hn : n ≠ 0) {x : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (grade 𝒜 d)) :
    evenExtensionDpow d hd γ n x ∈ positiveEvenPart (grade 𝒜 d) := by
  rw [evenExtensionDpow_of_mem d hd γ n hx]
  exact (evenExtensionDividedPowers d hd γ).dpow_mem hn hx

private theorem evenExtensionDpow_dpow (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {m n : ℕ} (hm : m ≠ 0) {x : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (grade 𝒜 d)) :
    evenExtensionDpow d hd γ n (evenExtensionDpow d hd γ m x) =
      dividedPowerMonomialCoefficient n m * evenExtensionDpow d hd γ (n * m) x := by
  rw [evenExtensionDpow_of_mem d hd γ n (evenExtensionDpow_mem d hd γ hm hx),
    evenExtensionDpow_of_mem d hd γ (n * m) hx,
    ← uniformBell_eq_dividedPowerMonomialCoefficient n hm]
  simp only [evenExtensionDpow_of_mem d hd γ m hx]
  exact congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_comp
    (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hm hx)

/-- The divided powers of $A\langle T \rangle$ for a variable $T$ of positive even degree. -/
@[no_expose, stacks 09PI "even_variable_divided_powers"]
noncomputable def evenVariableDividedPowerStructure
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) :
    DividedPowerStructure (EvenVariableAlgebra.grade 𝒜 d) where
  dpow := evenExtensionDpow d hd γ
  dpow_null hx := by simp [evenExtensionDpow, hx]
  dpow_zero hx := evenExtensionDpow_index_zero d hd γ hx
  dpow_one {x} hx := (evenExtensionDpow_of_mem d hd γ 1 hx).trans
    (congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_one
      (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hx))
  dpow_mem hn hx := evenExtensionDpow_mem d hd γ hn hx
  dpow_mem_grade _ hx hxgrade := evenExtensionDpow_mem_grade d hd γ hx hxgrade
  dpow_mul {m n x} hx := by
    simp only [evenExtensionDpow_of_mem d hd γ _ hx]
    exact congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).mul_dpow
      (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hx)
  dpow_mul_even {n _ _} _ hx hy := evenExtensionDpow_mul d hd γ n hx hy
  dpow_mul_odd {n _ _ _ _} hn hx hy := evenExtensionDpow_oddProduct_zero d hd γ hx hy n hn
  dpow_add {n _ _} hx hy := evenExtensionDpow_add d hd γ n hx hy
  dpow_dpow hm _ hx := evenExtensionDpow_dpow d hd γ hm hx

/-- The divided powers of $A\langle T \rangle$ extend those of $A$. -/
@[stacks 09PI "even_variable_divided_powers"]
theorem dpow_coeffEmbedding
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) :
    (evenVariableDividedPowerStructure d hd γ).dpow n (coeffEmbedding x) =
      coeffEmbedding (γ.dpow n x) := by
  simpa only [evenVariableDividedPowerStructure] using
    evenExtensionDpow_coeffEmbedding d hd γ n hx

/-- The divided powers $\gamma_n(T^{(i)}) = \frac{(ni)!}{n! (i!)^n} T^{(ni)}$ for $i > 0$. -/
@[stacks 09PI "even_variable_divided_powers"]
theorem dpow_monomial_one
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n i : ℕ) (hi : 0 < i) :
    (evenVariableDividedPowerStructure d hd γ).dpow n (monomial i (1 : A)) =
      monomial (n * i) (dividedPowerMonomialCoefficient n i • (1 : A)) := by
  simpa only [evenVariableDividedPowerStructure] using
    evenExtensionDpow_monomial_one d hd γ n i hi

end Structure

/-- The divided powers of the variable $T$ are the elements $T^{(n)}$. -/
theorem evenVariableDividedPowerStructure_dpow_monomial_one
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
    (γ : DividedPowerStructure 𝒜) (d : ℕ) [Fact (Even d)] (hd : 0 < d) (n : ℕ) :
    (evenVariableDividedPowerStructure d hd γ).dpow n
        (EvenVariableAlgebra.monomial 1 (1 : A)) = EvenVariableAlgebra.monomial n (1 : A) := by
  simpa [dividedPowerMonomialCoefficient, Nat.div_self (Nat.factorial_pos n)] using
    dpow_monomial_one d hd γ n 1 (by lia)

end DividedPowers.TateResolution
