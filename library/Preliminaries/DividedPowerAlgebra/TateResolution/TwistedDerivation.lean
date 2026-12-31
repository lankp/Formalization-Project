/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TwistedDerivation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a new proof without homogeneous
components.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.SignRule

/-!
# Derivations along a homomorphism

A derivation along a ring homomorphism from an extension by a set of divided power variables is
determined by its values at the coefficients, the variables and their divided powers.

## Main results

* `DividedPowers.TateResolution.eq_zero_of_twisted_graded_leibniz`: such a derivation is zero if
  these values are zero.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

public section

namespace DividedPowers.TateResolution

universe u v w y z

variable {R : Type u} {A : Type v} {C : Type z} {A' : Type y} {J : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C] [Ring A']
  {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ}
  {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  {δ : DividedPowerStructure Cᵢ}
  {ι : A →ₐ[R] C} {T : J → C} {d : ℕ} {hd : 0 < d}

/-- Let $\varphi \colon C \to A'$ be a ring homomorphism from the extension of $A$ by the variables
$T_j$, and $E \colon C \to A'$ an additive map with $E(xy) = E(x)\varphi(y) + (-1)^i\varphi(x)E(y)$
for $x$ of degree $i$. If $E$ vanishes in degree $0$, on $A$, on the $T_j$ and on their divided
powers, then $E = 0$. -/
theorem eq_zero_of_twisted_graded_leibniz
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (φ : C →+* A') (E : C →+ A')
    (hzero : ∀ x : C, x ∈ Cᵢ 0 → E x = 0)
    (hleib : ∀ (i k : ℕ) (x y : C), x ∈ Cᵢ i → y ∈ Cᵢ k →
      E (x * y) = E x * φ y + (-1 : A') ^ i * (φ x * E y))
    (hcoeff : ∀ a : A, E (ι a) = 0)
    (hgen : ∀ j : J, E (T j) = 0)
    (hdp : ∀ (j : J) (n : ℕ), E (δ.dpow n (T j)) = 0) (x : C) : E x = 0 := by
  have hmul (a b : C) : E (a * b) = E a * φ b + φ (signRingHom Cᵢ 1 a) * E b := by
    induction a using DirectSum.Decomposition.inductionOn Cᵢ with
    | zero => simp
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn Cᵢ with
      | zero => simp
      | homogeneous b =>
        rw [hleib i _ a b a.2 b.2, signRingHom_one_of_mem Cᵢ a.2, neg_one_pow_smul, map_mul,
          map_pow,
          map_neg, map_one, mul_assoc]
      | add b c hb hc =>
        simp only [mul_add, map_add, hb, hc]
        abel
    | add a c ha hc =>
      simp only [add_mul, map_add, ha, hc]
      abel
  let W : Subring C :=
    { E.ker with
      one_mem' := hzero 1 (SetLike.one_mem_graded Cᵢ)
      mul_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) ↦ by
        change E (a * b) = 0
        rw [hmul, ha, hb, zero_mul, mul_zero, add_zero] }
  exact hC.mem_of_generators_mem W hcoeff hgen hdp x

end DividedPowers.TateResolution
