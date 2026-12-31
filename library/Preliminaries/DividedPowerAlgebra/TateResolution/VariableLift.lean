/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenUniversalProperty
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Structure
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DividedPowerStructure
public import Preliminaries.DividedPowerAlgebra.TateResolution.UniversalProperty

/-!
# The mapping property of the algebra with one divided power variable

Let $A$ be strictly graded-commutative with divided powers on its positive even part and $d > 0$.
Degree-preserving homomorphisms from $A\langle T \rangle$ with $T$ of degree $d$ correspond to
degree-preserving homomorphisms from $A$ with the image of $T$. A homomorphism from
$A\langle T \rangle$ is compatible with divided powers if its restriction to $A$ is.

## Main results

* `DividedPowers.TateResolution.existsUnique_oddVariableExtension_ringHom`,
  `DividedPowers.TateResolution.existsUnique_evenVariableAlgebra_ringHom`: the mapping property.
* `DividedPowers.TateResolution.oddVariableExtension_ringHom_dpow`,
  `DividedPowers.TateResolution.evenVariableAlgebra_ringHom_dpow`: the compatibility with divided
  powers.
* `DividedPowers.TateResolution.DividedPowerStructure.dpow_add_odd_mul`:
  $\gamma_n(x + yt) = \gamma_n(x) + \gamma_{n - 1}(x) yt$ for $x$ positive even, $y$ odd and $t$
  homogeneous of odd degree.

## Implementation notes

The homomorphisms are ring homomorphisms. The algebra structures serve only to state the gradings,
so that the results apply to subrings with an algebra structure of their own.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v z

namespace DividedPowerStructure

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

omit [IsStrictlyGradedComm 𝒜] in
/-- The product of an odd element and a homogeneous element of odd degree is positive even. -/
theorem oddPart_mul_odd_mem_positiveEvenPart {q : ℕ} {y t : A}
    (hy : y ∈ oddPart 𝒜) (ht : t ∈ 𝒜 (2 * q + 1)) :
    y * t ∈ positiveEvenPart 𝒜 :=
  oddPart_mul_oddPart_mem 𝒜 hy (Submodule.mem_iSup_of_mem q ht)

/-- For $y$ odd, $t$ homogeneous of odd degree and $n > 1$ the element $\gamma_n(yt)$ is zero. -/
theorem dpow_odd_mul_odd_eq_zero (γ : DividedPowerStructure 𝒜) {n q : ℕ} {y t : A}
    (hn : 1 < n) (hy : y ∈ oddPart 𝒜) (ht : t ∈ 𝒜 (2 * q + 1)) :
    γ.dpow n (y * t) = 0 := by
  induction hy using Submodule.iSup_induction' generalizing n with
  | mem e y hy => exact γ.dpow_mul_odd hn hy ht
  | zero => rw [zero_mul, dpow_zero_eq_zero γ (by lia)]
  | add y y' hy hy' ih ih' =>
    have h := oddPart_mul_odd_mem_positiveEvenPart hy ht
    have h' := oddPart_mul_odd_mem_positiveEvenPart hy' ht
    rw [add_mul, γ.dpow_add h h']
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rcases Nat.lt_or_ge 1 ij.1 with h1 | h1
    · rw [ih h1, zero_mul]
    rcases Nat.lt_or_ge 1 ij.2 with h2 | h2
    · rw [ih' h2, mul_zero]
    rw [show ij.1 = 1 by lia, show ij.2 = 1 by lia, γ.dpow_one h, γ.dpow_one h', mul_assoc,
      ← evenPart_mul_comm 𝒜 (positiveEvenPart_le_evenPart 𝒜 h') t, mul_assoc y' t,
      mul_self_eq_zero_of_mem_odd 𝒜 _ (odd_two_mul_add_one q) ht, mul_zero, mul_zero]

/-- For $x$ positive even, $y$ odd and $t$ homogeneous of odd degree
$\gamma_n(x + yt) = \gamma_n(x) + \gamma_{n - 1}(x) yt$. -/
theorem dpow_add_odd_mul (γ : DividedPowerStructure 𝒜) {n q : ℕ} {x y t : A}
    (hn : n ≠ 0) (hx : x ∈ positiveEvenPart 𝒜) (hy : y ∈ oddPart 𝒜)
    (ht : t ∈ 𝒜 (2 * q + 1)) :
    γ.dpow n (x + y * t) = γ.dpow n x + γ.dpow (n - 1) x * (y * t) := by
  have h := oddPart_mul_odd_mem_positiveEvenPart hy ht
  rw [γ.dpow_add hx h, Finset.sum_eq_add_of_mem (n, 0) (n - 1, 1)
    (Finset.mem_antidiagonal.mpr (by lia)) (Finset.mem_antidiagonal.mpr (by lia))
    (by simp) fun ij hij hne ↦ ?_, γ.dpow_zero h, γ.dpow_one h, mul_one]
  rw [Finset.mem_antidiagonal] at hij
  have h2 : 1 < ij.2 := by
    by_contra hlt
    rcases (by lia : ij.2 = 0 ∨ ij.2 = 1) with hv | hv
    · exact hne.1 (Prod.ext (by lia) hv)
    · exact hne.2 (Prod.ext (by lia) hv)
  rw [γ.dpow_odd_mul_odd_eq_zero h2 hy ht, mul_zero]

end DividedPowerStructure

variable {R : Type u} {B : Type v} {D : Type z} [CommRing R] [Ring B] [Algebra R B]
  [Ring D] [Algebra R D]

section MappingProperty

variable (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]
  (𝒟 : ℕ → Submodule R D) [GradedAlgebra 𝒟] [IsStrictlyGradedComm 𝒟]

open OddVariableExtension in
/-- Let $d$ be odd. A degree-preserving homomorphism $B\langle T \rangle \to D$ is determined by
its restriction to $B$ and the image of $T$, and these are arbitrary. -/
@[stacks 09PH "mapping property"]
theorem existsUnique_oddVariableExtension_ringHom
    (h : B →+* D) (hgrade : ∀ (m : ℕ) (b : B), b ∈ ℬ m → h b ∈ 𝒟 m)
    (d : ℕ) (hodd : Odd d) (t : D) (ht : t ∈ 𝒟 d) :
    ∃! g : OddVariableExtension ℬ d →+* D,
      (∀ b : B, g (inclusion ℬ d b) = h b) ∧
      g (generator ℬ d) = t ∧
      (∀ (m : ℕ) (x : OddVariableExtension ℬ d), x ∈ grade ℬ d m → g x ∈ 𝒟 m) := by
  refine ⟨oddLift ℬ 𝒟 d hodd h hgrade t ht, ⟨oddLift_inclusion ℬ 𝒟 d hodd h hgrade t ht,
    oddLift_generator ℬ 𝒟 d hodd h hgrade t ht, oddLift_mem_grade ℬ 𝒟 d hodd h hgrade t ht⟩,
    fun g hg ↦ RingHom.ext fun x ↦ ?_⟩
  rw [← inclusion_fst_add_inclusion_snd_mul_generator ℬ d x]
  have hx (b : B) : g (inclusion ℬ d b) = oddLift ℬ 𝒟 d hodd h hgrade t ht (inclusion ℬ d b) :=
    (hg.1 b).trans (oddLift_inclusion ℬ 𝒟 d hodd h hgrade t ht b).symm
  rw [map_add, map_add, map_mul, map_mul, hg.2.1, oddLift_generator]
  exact congrArg₂ (fun a b ↦ a + b * t) (hx _) (hx _)

open EvenVariableAlgebra

private theorem monomial_eq_coeffEmbedding_mul (n : ℕ) (b : B) :
    monomial n b = coeffEmbedding b * monomial n (1 : B) := by
  rw [coeffEmbedding_apply, monomial_mul_monomial]
  simp

omit [GradedAlgebra ℬ] in
/-- Let $d > 0$ be even. A degree-preserving homomorphism $B\langle T \rangle \to D$ that maps
$T^{(n)}$ to $\delta_n(t)$ for an element $t$ of degree $d$ is determined by its restriction to
$B$ and by $t$, and these are arbitrary. -/
@[stacks 09PI "mapping property"]
theorem existsUnique_evenVariableAlgebra_ringHom (δ : DividedPowerStructure 𝒟)
    (h : B →+* D) (hgrade : ∀ (m : ℕ) (b : B), b ∈ ℬ m → h b ∈ 𝒟 m)
    (d : ℕ) (hd : 0 < d) (heven : Even d) (t : D) (ht : t ∈ 𝒟 d) :
    ∃! g : EvenVariableAlgebra B →+* D,
      (∀ b : B, g (coeffEmbedding b) = h b) ∧
      (∀ n : ℕ, g (monomial n (1 : B)) = δ.dpow n t) ∧
      (∀ (m : ℕ) (x : EvenVariableAlgebra B),
        x ∈ EvenVariableAlgebra.grade ℬ d m → g x ∈ 𝒟 m) := by
  refine ⟨evenLift ℬ 𝒟 d hd heven h hgrade δ t ht,
    ⟨evenLift_coeffEmbedding ℬ 𝒟 d hd heven h hgrade δ t ht,
      evenLift_monomial_one ℬ 𝒟 d hd heven h hgrade δ t ht,
      evenLift_mem_grade ℬ 𝒟 d hd heven h hgrade δ t ht⟩, fun g hg ↦ RingHom.ext fun x ↦ ?_⟩
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add n b x hx =>
    rw [map_add, map_add, hx, monomial_eq_coeffEmbedding_mul, map_mul, map_mul, hg.1, hg.2.1,
      evenLift_coeffEmbedding, evenLift_monomial_one]

end MappingProperty

section DividedPowers

variable (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] [IsStrictlyGradedComm ℬ]
  (β : DividedPowerStructure ℬ)
  (𝒟 : ℕ → Submodule R D) [GradedAlgebra 𝒟] [IsStrictlyGradedComm 𝒟]
  (δ : DividedPowerStructure 𝒟)

open OddVariableExtension in
/-- Let $d$ be odd. A degree-preserving homomorphism $B\langle T \rangle \to D$ whose restriction
to $B$ is compatible with divided powers is compatible with divided powers. -/
@[stacks 09PH "mapping property"]
theorem oddVariableExtension_ringHom_dpow
    (h : B →+* D) (hgrade : ∀ (m : ℕ) (b : B), b ∈ ℬ m → h b ∈ 𝒟 m)
    (hdpow : ∀ (n : ℕ) (b : B), b ∈ positiveEvenPart ℬ → δ.dpow n (h b) = h (β.dpow n b))
    (d : ℕ) (hd : 0 < d) (hodd : Odd d) (t : D) (ht : t ∈ 𝒟 d)
    (g : OddVariableExtension ℬ d →+* D)
    (hg1 : ∀ b : B, g (inclusion ℬ d b) = h b) (hg2 : g (generator ℬ d) = t)
    (n : ℕ) (x : OddVariableExtension ℬ d) (hx : x ∈ positiveEvenPart (grade ℬ d)) :
    δ.dpow n (g x) = g ((oddVariableDividedPowerStructure ℬ β d hd hodd).dpow n x) := by
  obtain ⟨hx₁, hx₂⟩ := (mem_positiveEvenPart_grade_iff hodd).mp hx
  have hq := hodd
  obtain ⟨q, rfl⟩ := hq
  set y := (coefficients ℬ (2 * q + 1) x).1
  set z := (coefficients ℬ (2 * q + 1) x).2
  have hxyz : inclusion ℬ (2 * q + 1) y + inclusion ℬ (2 * q + 1) z * generator ℬ (2 * q + 1) = x :=
    inclusion_fst_add_inclusion_snd_mul_generator ℬ _ x
  have hy := ringHom_mem_positiveEvenPart ℬ 𝒟 h hgrade hx₁
  have hz := ringHom_mem_oddPart ℬ 𝒟 h hgrade hx₂
  have hgx : g x = h y + h z * t := by rw [← hxyz, map_add, map_mul, hg1, hg1, hg2]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hgx, δ.dpow_zero (Submodule.add_mem _ hy
      (DividedPowerStructure.oddPart_mul_odd_mem_positiveEvenPart hz ht)),
      (oddVariableDividedPowerStructure ℬ β _ hd hodd).dpow_zero hx, map_one]
  · have hform := oddVariableDividedPowerStructure_dpow ℬ β _ hd hodd n hn y z hx₁ hx₂
    rw [hxyz] at hform
    rw [hgx, hform, map_add, map_mul, hg1, hg1, hg2, δ.dpow_add_odd_mul hn hy hz ht,
      hdpow n y hx₁, map_mul, hdpow (n - 1) y hx₁, mul_assoc]

open EvenVariableAlgebra

omit [GradedAlgebra ℬ] [IsStrictlyGradedComm ℬ] in
private theorem mem_positiveEvenPart_of_coeffEmbedding_mem {d : ℕ} {b : B}
    (hb : coeffEmbedding b ∈ positiveEvenPart (EvenVariableAlgebra.grade ℬ d)) :
    b ∈ positiveEvenPart ℬ := by
  have h (x : EvenVariableAlgebra B) (hx : x ∈ positiveEvenPart (EvenVariableAlgebra.grade ℬ d)) :
      x.coeff 0 ∈ positiveEvenPart ℬ := by
    induction hx using Submodule.iSup_induction' with
    | mem k x hx => exact Submodule.mem_iSup_of_mem k (by simpa using hx 0)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  simpa using h _ hb

private theorem monomial_eq_mul_dpow (d : ℕ) [Fact (Even d)] (hd : 0 < d) (n : ℕ) (b : B) :
    monomial n b =
      coeffEmbedding b * (evenVariableDividedPowerStructure d hd β).dpow n (monomial 1 1) := by
  rw [evenVariableDividedPowerStructure_dpow_monomial_one, ← monomial_eq_coeffEmbedding_mul]

/-- The algebra $B\langle T \rangle$ with $T$ of even degree is the stage of the variable $T$. -/
theorem mem_finiteVariableStage_evenVariable (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (x : EvenVariableAlgebra B) :
    x ∈ finiteVariableStage (evenVariableDividedPowerStructure d hd β) (coeffAlgHom (R := R))
      (fun _ : Unit ↦ monomial 1 1) {()} := by
  induction x using EvenVariableAlgebra.induction_on with
  | zero => exact Subring.zero_mem _
  | add n b x hx =>
    refine Subring.add_mem _ ?_ hx
    rw [monomial_eq_mul_dpow ℬ β d hd n b]
    apply Subring.mul_mem
    · exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
    · exact Subring.subset_closure (Or.inr ⟨(), by simp, Or.inr ⟨n, rfl⟩⟩)

/-- Let $d > 0$ be even. A degree-preserving homomorphism $B\langle T \rangle \to D$ whose
restriction to $B$ is compatible with divided powers and that maps $T^{(n)}$ to $\delta_n(t)$ is
compatible with divided powers. -/
@[stacks 09PI "mapping property"]
theorem evenVariableAlgebra_ringHom_dpow
    (h : B →+* D)
    (hdpow : ∀ (n : ℕ) (b : B), b ∈ positiveEvenPart ℬ → δ.dpow n (h b) = h (β.dpow n b))
    (d : ℕ) [Fact (Even d)] (hd : 0 < d) (t : D) (ht : t ∈ 𝒟 d)
    (g : EvenVariableAlgebra B →+* D)
    (hg1 : ∀ b : B, g (coeffEmbedding b) = h b)
    (hg2 : ∀ n : ℕ, g (monomial n (1 : B)) = δ.dpow n t)
    (hg3 : ∀ (m : ℕ) (x : EvenVariableAlgebra B),
      x ∈ EvenVariableAlgebra.grade ℬ d m → g x ∈ 𝒟 m)
    (n : ℕ) (x : EvenVariableAlgebra B)
    (hx : x ∈ positiveEvenPart (EvenVariableAlgebra.grade ℬ d)) :
    δ.dpow n (g x) = g ((evenVariableDividedPowerStructure d hd β).dpow n x) := by
  refine ringHom_dpow_of_finiteVariableStage ℬ (EvenVariableAlgebra.grade ℬ d) 𝒟
    (evenVariableDividedPowerStructure d hd β) δ (coeffAlgHom (R := R)) (fun _ ↦ monomial 1 1) {()}
    (fun _ ↦ d) (fun m b hb ↦ (coeffEmbedding_mem_grade_iff ℬ d m b).mpr hb)
    (fun _ ↦ by simpa only [one_mul] using monomial_one_mem_grade ℬ d 1) g hg3
    (fun k b hb ↦ ?_) (fun k _ _ ↦ ?_) (mem_finiteVariableStage_evenVariable ℬ β d hd x) hx n
  · have hb' := mem_positiveEvenPart_of_coeffEmbedding_mem ℬ hb
    rw [coeffAlgHom_apply, dpow_coeffEmbedding d hd β k hb', hg1, hg1, hdpow k b hb']
  · rw [evenVariableDividedPowerStructure_dpow_monomial_one ℬ β d hd, hg2, hg2,
      δ.dpow_one (mem_positiveEvenPart_of_even 𝒟 d hd Fact.out ht)]

end DividedPowers

end DividedPowers.TateResolution
