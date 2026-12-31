/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDerivation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the predicate in a module of its
own; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.MappingProperty

/-!
# Extensions by a set of divided power variables of one degree

The extensions of a graded algebra with divided powers by a set of variables of one positive
degree, and their mapping property. The coefficients may have positive degrees.

## Main definitions

* `DividedPowers.TateResolution.IsSetVariableExtension`: the algebra $C$ is the extension of $A$ by
  the variables $T_j$ of degree $d$.

## Main results

* `DividedPowers.TateResolution.IsSetVariableExtension.existsUnique_ringHom`: the mapping property.
* `DividedPowers.TateResolution.IsSetVariableExtension.mem_of_generators_mem`: a subring that
  contains the coefficients, the variables and their divided powers is $C$.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w y z

/-- The graded algebra with divided powers $C$ is the extension of $A$ by the variables $T_j$ of
degree $d > 0$. -/
structure IsSetVariableExtension
    {R : Type u} {A : Type v} {C : Type z} {J : Type w}
    [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    (γ : DividedPowerStructure Aᵢ)
    (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
    (δ : DividedPowerStructure Cᵢ)
    (ι : A →ₐ[R] C) (T : J → C) (d : ℕ) (hd : 0 < d) : Prop where
  /-- The coefficient map is injective. -/
  coefficient_injective : Function.Injective ι
  /-- The coefficient map preserves homogeneous degrees. -/
  coefficient_grade : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → ι a ∈ Cᵢ m
  /-- The coefficient map preserves divided powers. -/
  coefficient_dpow : ∀ (n : ℕ) (a : A), a ∈ positiveEvenPart Aᵢ →
    δ.dpow n (ι a) = ι (γ.dpow n a)
  /-- Each adjoined variable is homogeneous of degree `d`. -/
  generator_mem : ∀ j : J, T j ∈ Cᵢ d
  /-- The finite variable stages cover the extension. -/
  finite_support : ∀ x : C, ∃ S : Finset J, x ∈ finiteVariableStage δ ι T S
  /-- A stage with one more variable is the extension of the stage by this variable. -/
  successor : ∀ (S : Finset J) (j : J), j ∉ S → IsOneVariableStage δ ι T S j d hd

variable {R : Type u} {A : Type v} {C : Type z} {J : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
  {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ}
  {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  {δ : DividedPowerStructure Cᵢ} {ι : A →ₐ[R] C} {T : J → C} {d : ℕ} {hd : 0 < d}

/-- A subring that contains the coefficients, the variables and their divided powers contains every
element of the extension. -/
theorem IsSetVariableExtension.mem_of_generators_mem
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd) (W : Subring C) (hι : ∀ a, ι a ∈ W)
    (hT : ∀ j, T j ∈ W) (hdpow : ∀ j n, δ.dpow n (T j) ∈ W) (x : C) : x ∈ W := by
  obtain ⟨S, hS⟩ := hC.finite_support x
  refine (Subring.closure_le.2 ?_ : finiteVariableStage δ ι T S ≤ W) hS
  rintro _ (⟨a, rfl⟩ | ⟨j, -, rfl | ⟨n, rfl⟩⟩)
  exacts [hι a, hT j, hdpow j n]

/-- Let $C$ be the extension of $A$ by the variables $T_j$ of degree $d$. A homomorphism
$f \colon A \to D$ of graded rings with divided powers and elements $t_j \in D$ of degree $d$ extend
uniquely to a homomorphism $C \to D$ of graded rings with divided powers with $T_j \mapsto t_j$. -/
theorem IsSetVariableExtension.existsUnique_ringHom {D : Type y} [Ring D] [Algebra R D]
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
    (ε : DividedPowerStructure Dᵢ) (f : A →+* D) (t : J → D)
    (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m)
    (hfdp : ∀ (n : ℕ) (a : A), a ∈ positiveEvenPart Aᵢ → ε.dpow n (f a) = f (γ.dpow n a))
    (ht : ∀ j : J, t j ∈ Dᵢ d) :
    ∃! G : C →+* D,
      (∀ a : A, G (ι a) = f a) ∧ (∀ j : J, G (T j) = t j) ∧
      (∀ (m : ℕ) (x : C), x ∈ Cᵢ m → G x ∈ Dᵢ m) ∧
      (∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ → ε.dpow n (G x) = G (δ.dpow n x)) :=
  existsUnique_ringHom_of_isOneVariableStage ε (fun _ ↦ d) f t Aᵢ hC.coefficient_injective
    hC.coefficient_grade hC.generator_mem (fun _ ↦ hd) hC.finite_support hC.successor hf
    (fun n a ha ↦ ⟨_, hC.coefficient_dpow n a ha, hfdp n a ha⟩) ht

end DividedPowers.TateResolution
