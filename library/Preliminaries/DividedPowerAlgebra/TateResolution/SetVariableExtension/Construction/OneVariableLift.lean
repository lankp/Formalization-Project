/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/Construction/
OneVariableLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableLift

/-!
# Homomorphisms from an algebra with one divided power variable

A homomorphism of graded algebras with divided powers from $A\langle T \rangle$ is given by its
restriction to $A$ and by the image of $T$, a homogeneous element of degree $\deg T$.

## Main results

* `DividedPowers.TateResolution.existsUnique_oddVariable_dividedPower_lift`: the variable has odd
  degree.
* `DividedPowers.TateResolution.existsUnique_evenVariable_dividedPower_lift`: the variable has
  even degree.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v z

variable {R : Type u} {A : Type v} {D : Type z} [CommRing R] [Ring A] [Ring D] [Algebra R A]
  [Algebra R D] (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (γ : DividedPowerStructure Aᵢ)
  (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
  (ε : DividedPowerStructure Dᵢ)

open OddVariableExtension in
/-- Let $d$ be odd and $t \in D_d$. A homomorphism $f : A \to D$ of graded algebras with divided
powers has a unique extension to $A\langle T \rangle$ with $T \mapsto t$. -/
theorem existsUnique_oddVariable_dividedPower_lift
    (f : A →ₐ[R] D) (hf : ∀ m a, a ∈ Aᵢ m → f a ∈ Dᵢ m)
    (hfDP : ∀ n a, a ∈ positiveEvenPart Aᵢ → ε.dpow n (f a) = f (γ.dpow n a))
    (d : ℕ) (hd : 0 < d) (hodd : Odd d) (t : D) (ht : t ∈ Dᵢ d) :
    ∃! g : OddVariableExtension Aᵢ d →ₐ[R] D,
      (∀ a, g (inclusion Aᵢ d a) = f a) ∧
      g (generator Aᵢ d) = t ∧
      (∀ m x, x ∈ grade Aᵢ d m → g x ∈ Dᵢ m) ∧
      (∀ n x, x ∈ positiveEvenPart (grade Aᵢ d) →
        ε.dpow n (g x) =
          g ((oddVariableDividedPowerStructure Aᵢ γ d hd hodd).dpow n x)) := by
  obtain ⟨g, ⟨hg₁, hg₂, hg₃⟩, huniq⟩ :=
    existsUnique_oddVariableExtension_ringHom Aᵢ Dᵢ (f : A →+* D) hf d hodd t ht
  refine ⟨{ g with commutes' := fun r ↦ (hg₁ (algebraMap R A r)).trans (f.commutes r) },
    ⟨hg₁, hg₂, hg₃, fun n x hx ↦ ?_⟩, fun k hk ↦ AlgHom.toRingHom_injective
      (huniq k ⟨hk.1, hk.2.1, hk.2.2.1⟩)⟩
  exact oddVariableExtension_ringHom_dpow Aᵢ γ Dᵢ ε (f : A →+* D) hf hfDP d hd hodd t ht g hg₁ hg₂
    n x hx

open EvenVariableAlgebra in
/-- Let $d > 0$ be even and $t \in D_d$. A homomorphism $f : A \to D$ of graded algebras with
divided powers has a unique extension to $A\langle T \rangle$ with $T \mapsto t$. -/
theorem existsUnique_evenVariable_dividedPower_lift
    (f : A →ₐ[R] D) (hf : ∀ m a, a ∈ Aᵢ m → f a ∈ Dᵢ m)
    (hfDP : ∀ n a, a ∈ positiveEvenPart Aᵢ → ε.dpow n (f a) = f (γ.dpow n a))
    (d : ℕ) (hd : 0 < d) [Fact (Even d)] (t : D) (ht : t ∈ Dᵢ d) :
    ∃! g : EvenVariableAlgebra A →ₐ[R] D,
      (∀ a, g (coeffEmbedding a) = f a) ∧
      g (monomial 1 1) = t ∧
      (∀ m x, x ∈ grade Aᵢ d m → g x ∈ Dᵢ m) ∧
      (∀ n x, x ∈ positiveEvenPart (grade Aᵢ d) →
        ε.dpow n (g x) = g ((evenVariableDividedPowerStructure d hd γ).dpow n x)) := by
  obtain ⟨g, ⟨hg₁, hg₂, hg₃⟩, huniq⟩ :=
    existsUnique_evenVariableAlgebra_ringHom Aᵢ Dᵢ ε (f : A →+* D) hf d hd Fact.out t ht
  refine ⟨{ g with commutes' := fun r ↦ (hg₁ (algebraMap R A r)).trans (f.commutes r) },
    ⟨hg₁, (hg₂ 1).trans (ε.dpow_one (mem_positiveEvenPart_of_even Dᵢ d hd Fact.out ht)), hg₃,
      evenVariableAlgebra_ringHom_dpow Aᵢ γ Dᵢ ε (f : A →+* D) hfDP d hd t ht g hg₁ hg₂ hg₃⟩,
    fun k hk ↦ AlgHom.toRingHom_injective (huniq k ⟨hk.1, fun n ↦ ?_, hk.2.2.1⟩)⟩
  have hT : monomial 1 1 ∈ positiveEvenPart (grade Aᵢ d) :=
    mem_positiveEvenPart_of_even _ d hd Fact.out
      (by simpa only [one_mul] using monomial_one_mem_grade Aᵢ d 1)
  have h := hk.2.2.2 n _ hT
  rw [evenVariableDividedPowerStructure_dpow_monomial_one Aᵢ γ d hd, hk.2.1] at h
  exact h.symm

end DividedPowers.TateResolution
