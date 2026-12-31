/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenVariable

/-!
# The filtration by the exponent of an even variable

Let $A\langle T \rangle$ be the extension of a graded algebra $A$ by a variable of even degree
$d$. The submodules $F_p = \bigoplus_{n \le p} A\, T^{(n)}$ are a filtration of
$A\langle T \rangle$ that the differential preserves.

## Main definitions

* `DividedPowers.TateResolution.EvenVariableAlgebra.coeffFiltration`: the submodule $F_p$, for
  $p \in \mathbb{Z}$.
* `DividedPowers.TateResolution.EvenVariableAlgebra.coeffLinearMap`: the coefficient of $T^{(n)}$.

## Main results

* `DividedPowers.TateResolution.EvenVariableAlgebra.mem_coeffFiltration_of_mem_grade`: the
  elements of degree $m$ lie in $F_p$ if $m \le pd$.
* `DividedPowers.TateResolution.evenPolynomialDifferential_mem_coeffFiltration`: the differential
  preserves $F_p$.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 0GZ6](https://stacks.math.columbia.edu/tag/0GZ6)
-/

@[expose] public noncomputable section

namespace DividedPowers.TateResolution

universe u v w

namespace EvenVariableAlgebra

section Defs

variable {A : Type v} [Ring A]

/-- The elements $\sum_n a_n T^{(n)}$ with $a_n = 0$ for $n > p$. -/
def coeffFiltration (S : Type u) (A : Type v) [CommRing S] [Ring A] [Algebra S A]
    (p : ℤ) : Submodule S (EvenVariableAlgebra A) where
  carrier := {x | ∀ n : ℕ, p < (n : ℤ) → x.coeff n = 0}
  zero_mem' n _ := by simp
  add_mem' {x y} hx hy n hn := by
    rw [coeff_add, Finsupp.add_apply, hx n hn, hy n hn, add_zero]
  smul_mem' c x hx n hn := by
    rw [coeff_smul, Finsupp.smul_apply, hx n hn, smul_zero]

variable (S : Type u) [CommRing S] [Algebra S A]

/-- The coefficients of a difference. -/
@[simp]
theorem coeff_sub (x y : EvenVariableAlgebra A) :
    (x - y).coeff = x.coeff - y.coeff := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

/-- An element lies in $F_p$ if its coefficients of $T^{(n)}$ vanish for $n > p$. -/
@[simp]
theorem mem_coeffFiltration {p : ℤ} {x : EvenVariableAlgebra A} :
    x ∈ coeffFiltration S A p ↔ ∀ n : ℕ, p < (n : ℤ) → x.coeff n = 0 := Iff.rfl

/-- The filtration is increasing. -/
theorem coeffFiltration_mono : Monotone (coeffFiltration S A) :=
  fun _ _ hpq _ hx n hn ↦ hx n (lt_of_le_of_lt hpq hn)

/-- The element $a T^{(n)}$ lies in $F_p$ for $n \le p$. -/
theorem monomial_mem_coeffFiltration {p : ℤ} {n : ℕ} (hn : (n : ℤ) ≤ p) (a : A) :
    monomial n a ∈ coeffFiltration S A p := by
  intro k hk
  rw [coeff_monomial, Finsupp.single_eq_of_ne (show k ≠ n by lia)]

/-- $F_p = 0$ for $p < 0$. -/
theorem coeffFiltration_eq_bot {p : ℤ} (hp : p < 0) : coeffFiltration S A p = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  have hx0 : x = 0 :=
    EvenVariableAlgebra.ext (Finsupp.ext fun n ↦ by simpa using hx n (by lia))
  simp [hx0]

end Defs

section Grade

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (S : Type w) [CommRing S] [Algebra S A]

/-- The elements of degree $m$ lie in $F_p$ if $m \le pd$. -/
theorem mem_coeffFiltration_of_mem_grade (𝒜 : ℕ → Submodule R A) {d m : ℕ} (hd : 0 < d)
    {p : ℤ} (hp : (m : ℤ) ≤ p * d) {x : EvenVariableAlgebra A} (hx : x ∈ grade 𝒜 d m) :
    x ∈ coeffFiltration S A p := by
  intro n hn
  have hlt : (m : ℤ) < (n : ℤ) * d := by
    have h1 : (p + 1) * (d : ℤ) ≤ (n : ℤ) * d :=
      mul_le_mul_of_nonneg_right (by lia) (by positivity)
    have h2 : (0 : ℤ) < d := by exact_mod_cast hd
    nlinarith
  have hnd : ¬ n * d ≤ m := fun h ↦ not_le.2 hlt (by exact_mod_cast h)
  simpa [hnd] using (mem_grade_iff 𝒜 d m x).1 hx n

end Grade

section GradedPiece

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- The coefficient of $T^{(n)}$ as a linear map. -/
def coeffLinearMap (S : Type w) (A : Type v) [CommRing S] [Ring A] [Algebra S A]
    (n : ℕ) : EvenVariableAlgebra A →ₗ[S] A where
  toFun x := x.coeff n
  map_add' x y := by rw [coeff_add, Finsupp.add_apply]
  map_smul' c x := by rw [coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

/-- The linear map sends an element to its coefficient of $T^{(n)}$. -/
@[simp]
theorem coeffLinearMap_apply (S : Type w) [CommRing S] [Algebra S A] (n : ℕ)
    (x : EvenVariableAlgebra A) : coeffLinearMap S A n x = x.coeff n := rfl

end GradedPiece

end EvenVariableAlgebra

section Differential

open EvenVariableAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (f : A)

/-- The differential preserves $F_p$. -/
theorem evenPolynomialDifferential_mem_coeffFiltration (S : Type w) [CommRing S]
    [Algebra S A] {p : ℤ} {x : EvenVariableAlgebra A} (hx : x ∈ coeffFiltration S A p) :
    evenPolynomialDifferential 𝒜 dA f x ∈ coeffFiltration S A p := by
  intro n hn
  rw [evenPolynomialDifferential_coeff 𝒜 dA f, hx n hn, hx (n + 1) (by push_cast; lia)]
  simp

end Differential

end DividedPowers.TateResolution
