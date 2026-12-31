/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable

/-!
# The positive even part of the algebra with an even variable

Let $A$ be strictly graded-commutative with divided powers $\gamma$ on its positive even part. In
$A\langle T \rangle$ the composition axiom gives
$\gamma_n(T^{(i)}) = \frac{(ni)!}{n! (i!)^n} T^{(ni)}$. The even part of $A$ with $\gamma$ is a
divided power ring.

## Main definitions

* `DividedPowers.TateResolution.dividedPowerMonomialCoefficient`: the number
  $\frac{(ni)!}{n! (i!)^n}$.

## Main results

* `DividedPowers.TateResolution.EvenVariableAlgebra.monomial_mem_positiveEvenPart`: a monomial
  with an even coefficient and a positive exponent is in the positive even part.

## References

* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

/-- The coefficient $\frac{(ni)!}{n! (i!)^n}$ of $\gamma_n(T^{(i)})$, which the composition axiom
forces. [Stacks, Tag 09PI] prints the coefficient $1$. It is an `abbrev` so that `simp` sees the
quotient. -/
abbrev dividedPowerMonomialCoefficient (n i : ℕ) : ℕ :=
  (n * i).factorial / (n.factorial * i.factorial ^ n)

/-- The coefficient for $i = 1$ is $1$. -/
@[simp] theorem dividedPowerMonomialCoefficient_one_right (n : ℕ) :
    dividedPowerMonomialCoefficient n 1 = 1 := by
  simp only [dividedPowerMonomialCoefficient, mul_one, Nat.factorial_one, one_pow]
  exact Nat.div_self (Nat.factorial_pos n)

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

section PositiveEvenPart

variable {𝒜 : ℕ → Submodule R A}

namespace EvenVariableAlgebra

/-- A monomial $a T^{(i)}$ with $i > 0$ and an even coefficient lies in the positive even part. -/
theorem monomial_mem_positiveEvenPart {d : ℕ} (hdeven : Even d) (hd : 0 < d)
    {i : ℕ} (hi : 0 < i) {a : A} (ha : a ∈ evenPart 𝒜) :
    monomial i a ∈ positiveEvenPart (grade 𝒜 d) := by
  obtain ⟨d₀, hdd⟩ := hdeven
  have hd₀ : 0 < d₀ := by lia
  have hik : i * d = 2 * (i * d₀) := by rw [hdd]; ring
  have hposk : 0 < i * d₀ := Nat.mul_pos hi hd₀
  induction ha using Submodule.iSup_induction' with
  | mem e a ha =>
      refine mem_positiveEvenPart_of_mem_grade (grade 𝒜 d) (d := e + i * d₀) (by lia) ?_
      have h2 := monomial_mem_grade 𝒜 d i (2 * e) ha
      rwa [show 2 * e + i * d = 2 * (e + i * d₀) from by lia] at h2
  | zero => simp
  | add a a' _ _ ih ih' =>
      rw [monomial_add]
      exact Submodule.add_mem _ ih ih'

end EvenVariableAlgebra

end PositiveEvenPart

section Structure

open scoped BigOperators

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

open EvenVariableAlgebra

private def evenSubalgebra
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : Subalgebra R A where
  carrier := evenPart 𝒜
  add_mem' := (evenPart 𝒜).add_mem
  mul_mem' := evenPart_mul_mem 𝒜
  algebraMap_mem' r := by
    change algebraMap R A r ∈ evenPart 𝒜
    rw [Algebra.algebraMap_eq_smul_one]
    exact (evenPart 𝒜).smul_mem r (one_mem_evenPart 𝒜)

private instance evenSubalgebraCommRing
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] :
    CommRing (evenSubalgebra 𝒜) :=
  { (inferInstance : Ring (evenSubalgebra 𝒜)) with
    mul_comm := by
      intro x y
      apply Subtype.ext
      exact evenPart_mul_comm 𝒜 x.property (y : A) }

private def positiveEvenIdeal
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] :
    Ideal (evenSubalgebra 𝒜) where
  carrier := {x | (x : A) ∈ positiveEvenPart 𝒜}
  zero_mem' := (positiveEvenPart 𝒜).zero_mem
  add_mem' := fun hx hy ↦ (positiveEvenPart 𝒜).add_mem hx hy
  smul_mem' := fun a _x hx ↦ evenPart_mul_positiveEvenPart 𝒜 a.property hx

private theorem dpow_mul_of_mem_evenPart (γ : DividedPowerStructure 𝒜) (n : ℕ) {a x : A}
    (ha : a ∈ evenPart 𝒜) (hx : x ∈ positiveEvenPart 𝒜) :
    γ.dpow n (a * x) = a ^ n * γ.dpow n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [γ.dpow_zero hx, γ.dpow_zero (evenPart_mul_positiveEvenPart 𝒜 ha hx), pow_zero, one_mul]
  · exact γ.dpow_mul_even hn ha hx

private def baseDividedPowers (γ : DividedPowerStructure 𝒜) :
    DividedPowers (positiveEvenIdeal 𝒜) where
  dpow n x := ⟨γ.dpow n (x : A), by
    by_cases hx : (x : A) ∈ positiveEvenPart 𝒜
    · exact dpow_mem_evenPart 𝒜 γ n hx
    · rw [γ.dpow_null hx]
      exact (evenSubalgebra 𝒜).zero_mem⟩
  dpow_null hx := Subtype.ext (γ.dpow_null hx)
  dpow_zero hx := Subtype.ext (γ.dpow_zero hx)
  dpow_one hx := Subtype.ext (γ.dpow_one hx)
  dpow_mem hn hx := γ.dpow_mem hn hx
  dpow_add hx hy := Subtype.ext ((γ.dpow_add hx hy).trans (by simp))
  dpow_mul {n a _} hx := Subtype.ext (dpow_mul_of_mem_evenPart γ n a.property hx)
  mul_dpow hx := Subtype.ext ((γ.dpow_mul hx).trans (by simp))
  dpow_comp hn hx := Subtype.ext ((γ.dpow_dpow_eq_uniformBell_mul hn hx).trans (by simp))

end Structure

end DividedPowers.TateResolution
