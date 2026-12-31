/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedPolynomialMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the proof is a
case of the general mapping property.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroCore
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.MappingProperty

/-!
# The mapping property of algebras of divided power polynomials

Let $A$ be an algebra of divided power polynomials over $P$. A homomorphism from $A$ to a graded
algebra with divided powers is given by its restriction to $P$ and the images of the variables,
which can be chosen freely in the right degrees.

## Main results

* `DividedPowers.TateResolution.existsUnique_gradedDividedPowerPolynomial_map`: the mapping
  property.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

public section

namespace DividedPowers.TateResolution

universe u v w z

/-- Let $A$ be an algebra of divided power polynomials over $P$ in the variables $T_j$, and $D$ a
graded algebra with divided powers. An algebra homomorphism $f \colon P \to D_0$ and elements
$t_j \in D$ of the degrees of the $T_j$ extend uniquely to a homomorphism $A \to D$ of graded
algebras with divided powers with $T_j \mapsto t_j$. -/
@[stacks 09PN "mapping property"]
theorem existsUnique_gradedDividedPowerPolynomial_map
    {R : Type u} {P : Type v} {A : Type w} {D : Type z}
    [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
    [Ring D] [Algebra R D]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    [IsStrictlyGradedComm Aᵢ] (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (h : GradedDividedPowerPolynomial Aᵢ γ ι)
    (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ]
    [IsStrictlyGradedComm Dᵢ] (δ : DividedPowerStructure Dᵢ)
    (f : P →ₐ[R] D) (hf : ∀ p : P, f p ∈ Dᵢ 0)
    (t : (Σ n : ℕ, h.indices n) → D)
    (ht : ∀ j, t j ∈ Dᵢ (j.1 + 1)) :
    ∃! g : A →ₐ[R] D,
      (∀ p : P, g (ι p) = f p) ∧
      (∀ j : Σ n : ℕ, h.indices n, g (h.generator j) = t j) ∧
      (∀ (n : ℕ) (a : A), a ∈ Aᵢ n → g a ∈ Dᵢ n) ∧
      (∀ (n : ℕ) (a : A), a ∈ positiveEvenPart Aᵢ →
        g (γ.dpow n a) = δ.dpow n (g a)) := by
  have hf' (m : ℕ) (p : P) (hp : p ∈ degreeZeroGrade R P m) : f p ∈ Dᵢ m := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact hf p
    · rw [eq_zero_of_mem_degreeZeroGrade R P hm hp, map_zero]
      exact Submodule.zero_mem _
  have hι (m : ℕ) (p : P) (hp : p ∈ degreeZeroGrade R P m) : ι p ∈ Aᵢ m := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact h.coefficient_mem p
    · rw [eq_zero_of_mem_degreeZeroGrade R P hm hp, map_zero]
      exact Submodule.zero_mem _
  have hdp (n : ℕ) (p : P) (hp : p ∈ positiveEvenPart (degreeZeroGrade R P)) :
      ∃ q : P, γ.dpow n (ι p) = ι q ∧ δ.dpow n (f p) = f q := by
    obtain rfl : p = 0 := eq_zero_of_mem_positiveEvenPart_degreeZeroGrade R P hp
    refine ⟨if n = 0 then 1 else 0, ?_⟩
    rw [map_zero, map_zero]
    split_ifs with hn
    · rw [hn, γ.dpow_zero (Submodule.zero_mem _), δ.dpow_zero (Submodule.zero_mem _)]
      exact ⟨(map_one _).symm, (map_one _).symm⟩
    · rw [dpow_zero_eq_zero γ hn, dpow_zero_eq_zero δ hn]
      exact ⟨(map_zero _).symm, (map_zero _).symm⟩
  obtain ⟨G, hG, hGu⟩ := existsUnique_ringHom_of_isOneVariableStage (γ := γ) (ι := ι) δ
    (fun j ↦ j.1 + 1) f.toRingHom t (degreeZeroGrade R P) h.coefficient_injective hι
    h.generator_mem (fun j ↦ j.1.succ_pos) h.finite_support
    (fun S j hj ↦ (h.successor S j hj).imp fun _ hS ↦ hS.2) hf' hdp ht
  refine ⟨{ G with commutes' := fun r ↦ ?_ }, ⟨hG.1, hG.2.1, hG.2.2.1,
    fun n a ha ↦ (hG.2.2.2 n a ha).symm⟩, fun g hg ↦ AlgHom.ext fun a ↦ ?_⟩
  · exact (congrArg G (ι.commutes r).symm).trans ((hG.1 _).trans (f.commutes r))
  · exact DFunLike.congr_fun (hGu g.toRingHom
      ⟨hg.1, hg.2.1, hg.2.2.1, fun n a ha ↦ (hg.2.2.2 n a ha).symm⟩) a

end DividedPowers.TateResolution
