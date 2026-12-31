/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension

/-!
# Homomorphisms from the algebra with an odd variable

Let $d$ be odd, $g : A \to D$ a degree-preserving homomorphism of strictly graded-commutative
algebras and $\tau \in D_d$. Then $g$ extends to $A\langle T \rangle \to D$ with $T \mapsto \tau$.

## Main definitions

* `DividedPowers.TateResolution.oddLift`: the homomorphism $a + bT \mapsto g(a) + g(b)\tau$.

## Main results

* `DividedPowers.TateResolution.oddLift_mem_grade`: it preserves degrees.

## Implementation notes

The homomorphisms are ring homomorphisms. The algebra structures serve only to state the gradings,
so that the results apply to subrings with an algebra structure of their own.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open OddVariableExtension

universe u v w

variable {R : Type u} {A : Type v} {D : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring D] [Algebra R D]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (Dᵢ : ℕ → Submodule R D) [IsStrictlyGradedComm Dᵢ]

/-- The Koszul commutation rule for an element $\tau$ of degree $d$ and the image of $a$:
$\tau g(a) = g(\sigma^d(a)) \tau$, where $\sigma$ is the sign of the grading. -/
theorem mul_comm_signRingEquiv (d : ℕ) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (τ : D) (hτ : τ ∈ Dᵢ d) (a : A) :
    τ * g a = g (signRingEquiv Aᵢ d a) * τ := by
  induction a using DirectSum.Decomposition.inductionOn Aᵢ with
  | zero => simp
  | @homogeneous m a =>
    rw [signRingEquiv_of_mem Aᵢ d m a.property, neg_one_pow_smul, map_mul, map_pow, map_neg,
      map_one, IsStrictlyGradedComm.graded_comm (𝒜 := Dᵢ) hτ (hg m a a.property),
      neg_one_pow_smul, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

private theorem oddLift_mul (d : ℕ) (hd : Odd d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m) (τ : D) (hτ : τ ∈ Dᵢ d) (a b a' b' : A) :
    g (a * a') + g (a * b' + b * signRingEquiv Aᵢ d a') * τ =
      (g a + g b * τ) * (g a' + g b' * τ) := by
  have h (c : A) : g b * τ * g c = g b * g (signRingEquiv Aᵢ d c) * τ := by
    rw [mul_assoc, mul_comm_signRingEquiv Aᵢ Dᵢ d g hg τ hτ, ← mul_assoc]
  have h₀ : g b * τ * (g b' * τ) = 0 := by
    rw [← mul_assoc, h, mul_assoc, mul_self_eq_zero_of_mem_odd Dᵢ d hd hτ, mul_zero]
  rw [mul_add, add_mul, add_mul, h, h₀, map_mul, map_add, map_mul, map_mul, add_mul, add_zero,
    mul_assoc (g a) (g b')]
  abel

/-- The ring homomorphism $A\langle T \rangle \to D$ that extends $g$ and maps the variable to
$\tau$. -/
def oddLift (d : ℕ) (hd : Odd d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (τ : D) (hτ : τ ∈ Dᵢ d) : OddVariableExtension Aᵢ d →+* D where
  toFun x := g x.fst + g (show A from x.snd) * τ
  map_one' := by
    change g 1 + g 0 * τ = 1
    simp
  map_zero' := by
    change g 0 + g 0 * τ = 0
    simp
  map_add' x y := by
    change g (x.fst + y.fst) + g ((show A from x.snd) + (show A from y.snd)) * τ = _
    rw [map_add, map_add, add_mul]
    abel
  map_mul' x y := by exact oddLift_mul Aᵢ Dᵢ d hd g hg τ hτ x.fst x.snd y.fst y.snd

/-- The value of `oddLift` at $a + bT$ is $g(a) + g(b)\tau$. -/
theorem oddLift_apply (d : ℕ) (hd : Odd d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m) (τ : D) (hτ : τ ∈ Dᵢ d)
    (x : OddVariableExtension Aᵢ d) :
    oddLift Aᵢ Dᵢ d hd g hg τ hτ x = g x.fst + g (show A from x.snd) * τ := rfl

/-- `oddLift` extends $g$. -/
@[simp] theorem oddLift_inclusion (d : ℕ) (hd : Odd d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m) (τ : D) (hτ : τ ∈ Dᵢ d) (a : A) :
    oddLift Aᵢ Dᵢ d hd g hg τ hτ (inclusion Aᵢ d a) = g a := by
  change g a + g 0 * τ = g a
  simp

/-- `oddLift` maps the variable to $\tau$. -/
@[simp] theorem oddLift_generator (d : ℕ) (hd : Odd d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m) (τ : D) (hτ : τ ∈ Dᵢ d) :
    oddLift Aᵢ Dᵢ d hd g hg τ hτ (generator Aᵢ d) = τ := by
  change g 0 + g 1 * τ = τ
  simp

/-- `oddLift` preserves degrees. -/
theorem oddLift_mem_grade [GradedAlgebra Dᵢ] (d : ℕ) (hd : Odd d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m) (τ : D) (hτ : τ ∈ Dᵢ d)
    (m : ℕ) (z : OddVariableExtension Aᵢ d) (hz : z ∈ OddVariableExtension.grade Aᵢ d m) :
    oddLift Aᵢ Dᵢ d hd g hg τ hτ z ∈ Dᵢ m := by
  obtain ⟨h₁, h₂⟩ := (OddVariableExtension.mem_grade_iff Aᵢ d m z).mp hz
  rw [oddLift_apply]
  refine Submodule.add_mem _ (hg m _ h₁) ?_
  split_ifs at h₂ with hle
  · simpa only [Nat.sub_add_cancel hle] using SetLike.mul_mem_graded (hg _ _ h₂) hτ
  · have h₀ : (show A from z.snd) = 0 := (Submodule.mem_bot R).mp h₂
    rw [h₀, map_zero, zero_mul]
    exact Submodule.zero_mem _

end DividedPowers.TateResolution
