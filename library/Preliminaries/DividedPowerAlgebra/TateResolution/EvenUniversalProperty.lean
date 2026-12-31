/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenUniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable

/-!
# Homomorphisms from the algebra with an even variable

Let $d > 0$ be even, $g : A \to D$ a degree-preserving homomorphism to a strictly
graded-commutative algebra with divided powers $\delta$, and $\tau \in D_d$. Then $g$ extends to
$A\langle T \rangle \to D$ with $T^{(n)} \mapsto \delta_n(\tau)$.

## Main definitions

* `DividedPowers.TateResolution.evenLift`: the homomorphism
  $\sum a_n T^{(n)} \mapsto \sum g(a_n) \delta_n(\tau)$.

## Main results

* `DividedPowers.TateResolution.evenLift_mem_grade`: it preserves degrees.

## Implementation notes

The homomorphisms are ring homomorphisms. The algebra structures serve only to state the gradings,
so that the results apply to subrings with an algebra structure of their own.

## References

* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open EvenVariableAlgebra

universe u v w

variable {R : Type u} {A : Type v} {D : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring D] [Algebra R D]

/-- A homogeneous element of even degree commutes with every homogeneous element. -/
theorem mul_comm_of_mem_grade_even (Dᵢ : ℕ → Submodule R D) [IsStrictlyGradedComm Dᵢ]
    {k m : ℕ} {x y : D} (hx : x ∈ Dᵢ (2 * k)) (hy : y ∈ Dᵢ m) : x * y = y * x := by
  have heven : Even (2 * k * m) := ⟨k * m, by ring⟩
  rw [IsStrictlyGradedComm.graded_comm (𝒜 := Dᵢ) hx hy, heven.neg_one_pow, one_smul]

variable (Aᵢ : ℕ → Submodule R A) (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ]
  [IsStrictlyGradedComm Dᵢ]

private noncomputable def evenLiftAddHom (g : A →+* D) (δ : DividedPowerStructure Dᵢ) (τ : D) :
    EvenVariableAlgebra A →+ D where
  toFun x := x.coeff.sum fun n a ↦ g a * δ.dpow n τ
  map_zero' := Finsupp.sum_zero_index
  map_add' x y := Finsupp.sum_add_index' (by simp) fun n a b ↦ by rw [map_add, add_mul]

omit [Algebra R A] in
private theorem evenLiftAddHom_monomial (g : A →+* D) (δ : DividedPowerStructure Dᵢ) (τ : D)
    (n : ℕ) (a : A) : evenLiftAddHom Dᵢ g δ τ (monomial n a) = g a * δ.dpow n τ :=
  Finsupp.sum_single_index (h := fun n a ↦ g a * δ.dpow n τ) (by rw [map_zero, zero_mul])

omit [Algebra R A] in
private theorem evenLiftAddHom_mul (d : ℕ) (hd : 0 < d) (hdeven : Even d) (g : A →+* D)
    (δ : DividedPowerStructure Dᵢ) (τ : D) (hτ : τ ∈ Dᵢ d) (x y : EvenVariableAlgebra A) :
    evenLiftAddHom Dᵢ g δ τ (x * y) =
      evenLiftAddHom Dᵢ g δ τ x * evenLiftAddHom Dᵢ g δ τ y := by
  have hτ' := mem_positiveEvenPart_of_even Dᵢ d hd hdeven hτ
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add n a x hx =>
    rw [add_mul, map_add, map_add, add_mul, hx]
    congr 1
    clear hx
    induction y using EvenVariableAlgebra.induction_on with
    | zero => simp
    | add m b y hy =>
      rw [mul_add, map_add, map_add, mul_add, hy]
      congr 1
      simp only [monomial_mul_monomial, evenLiftAddHom_monomial, map_nsmul, map_mul]
      rw [mul_assoc (g a), ← mul_assoc _ (g b),
        evenPart_mul_comm Dᵢ (dpow_mem_evenPart Dᵢ δ n hτ'), mul_assoc (g b), δ.dpow_mul hτ',
        ← mul_assoc, nsmul_eq_mul, Nat.cast_comm, mul_assoc]

/-- The ring homomorphism $A\langle T \rangle \to D$ that extends $g$ and maps $T^{(n)}$ to
$\delta_n(\tau)$. -/
noncomputable def evenLift (d : ℕ) (hd : 0 < d) (hdeven : Even d) (g : A →+* D)
    (_hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (δ : DividedPowerStructure Dᵢ) (τ : D) (hτ : τ ∈ Dᵢ d) :
    EvenVariableAlgebra A →+* D where
  toFun x := x.coeff.sum fun n a ↦ g a * δ.dpow n τ
  map_one' := by
    refine (evenLiftAddHom_monomial Dᵢ g δ τ 0 1).trans ?_
    rw [map_one, δ.dpow_zero (mem_positiveEvenPart_of_even Dᵢ d hd hdeven hτ), one_mul]
  map_mul' := by exact evenLiftAddHom_mul Dᵢ d hd hdeven g δ τ hτ
  map_zero' := by exact map_zero (evenLiftAddHom Dᵢ g δ τ)
  map_add' := by exact map_add (evenLiftAddHom Dᵢ g δ τ)

/-- `evenLift` maps $a T^{(n)}$ to $g(a) \delta_n(\tau)$. -/
@[simp] theorem evenLift_monomial (d : ℕ) (hd : 0 < d) (hdeven : Even d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (δ : DividedPowerStructure Dᵢ) (τ : D) (hτ : τ ∈ Dᵢ d) (n : ℕ) (a : A) :
    evenLift Aᵢ Dᵢ d hd hdeven g hg δ τ hτ (monomial n a) = g a * δ.dpow n τ :=
  evenLiftAddHom_monomial Dᵢ g δ τ n a

/-- `evenLift` extends $g$. -/
@[simp] theorem evenLift_coeffEmbedding (d : ℕ) (hd : 0 < d) (hdeven : Even d)
    (g : A →+* D) (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (δ : DividedPowerStructure Dᵢ) (τ : D) (hτ : τ ∈ Dᵢ d) (a : A) :
    evenLift Aᵢ Dᵢ d hd hdeven g hg δ τ hτ (coeffEmbedding a) = g a := by
  rw [coeffEmbedding_apply, evenLift_monomial,
    δ.dpow_zero (mem_positiveEvenPart_of_even Dᵢ d hd hdeven hτ), mul_one]

/-- `evenLift` maps $T^{(n)}$ to $\delta_n(\tau)$. -/
theorem evenLift_monomial_one (d : ℕ) (hd : 0 < d) (hdeven : Even d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (δ : DividedPowerStructure Dᵢ) (τ : D) (hτ : τ ∈ Dᵢ d) (n : ℕ) :
    evenLift Aᵢ Dᵢ d hd hdeven g hg δ τ hτ (monomial n 1) = δ.dpow n τ := by
  rw [evenLift_monomial, map_one, one_mul]

/-- `evenLift` preserves degrees. -/
theorem evenLift_mem_grade (d : ℕ) (hd : 0 < d) (hdeven : Even d) (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    (δ : DividedPowerStructure Dᵢ) (τ : D) (hτ : τ ∈ Dᵢ d) (m : ℕ)
    (x : EvenVariableAlgebra A) (hx : x ∈ EvenVariableAlgebra.grade Aᵢ d m) :
    evenLift Aᵢ Dᵢ d hd hdeven g hg δ τ hτ x ∈ Dᵢ m := by
  refine EvenVariableAlgebra.homogeneous_induction_on hx ?_ (fun n a hn ha ↦ ?_)
    fun y z _ _ hy hz ↦ ?_
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [evenLift_monomial]
    simpa only [Nat.sub_add_cancel hn] using
      SetLike.mul_mem_graded (hg _ a ha) (dpow_mem_grade_of_even Dᵢ d hd hdeven δ τ hτ n)
  · rw [map_add]
    exact Submodule.add_mem _ hy hz

end DividedPowers.TateResolution
