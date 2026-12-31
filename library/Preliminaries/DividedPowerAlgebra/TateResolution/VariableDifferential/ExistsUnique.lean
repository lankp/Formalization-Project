/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/ExistsUnique.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddVariable

/-!
# The differential for one divided power variable

Let $A$ be a graded algebra with divided powers and a differential $d_A$ compatible with them, $T$
a variable of degree $d > 0$ and $f \in A_{d - 1}$ a cycle. Then $d_A$ extends uniquely to a
differential of $A\langle T \rangle$ compatible with divided powers that maps $T$ to $f$. If $f$
is not a cycle or $d_A$ does not have square zero, this holds for graded derivations.

## Main results

* `DividedPowers.TateResolution.existsUnique_differential_oddVariableExtension`,
  `DividedPowers.TateResolution.existsUnique_differential_evenVariableAlgebra`: the differential.
* `DividedPowers.TateResolution.existsUnique_gradedDerivation_oddVariableExtension`,
  `DividedPowers.TateResolution.existsUnique_gradedDerivation_evenVariableAlgebra`: the graded
  derivation.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open EvenVariableAlgebra OddVariableExtension

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  (γ : DividedPowerStructure 𝒜) (dA : A →ₗ[R] A) [IsCompatibleWithDifferential γ dA] (d : ℕ)

private theorem eq_oddExtensionDifferential [IsGradedDerivation 𝒜 dA] (hd : 0 < d)
    (hd_odd : Odd d) (f : A) (hf : f ∈ 𝒜 (d - 1))
    (D : OddVariableExtension 𝒜 d →ₗ[R] OddVariableExtension 𝒜 d)
    [IsGradedDerivation (OddVariableExtension.grade 𝒜 d) D]
    (hbase : ∀ x, D (inclusion 𝒜 d x) = inclusion 𝒜 d (dA x))
    (hgen : D (generator 𝒜 d) = inclusion 𝒜 d f) : D = oddExtensionDifferential 𝒜 dA d f := by
  have := oddExtensionDifferential_isGradedDerivation 𝒜 dA hd hd_odd hf
  have h (a b : A) : D (inclusion 𝒜 d a + inclusion 𝒜 d b * generator 𝒜 d) =
      oddExtensionDifferential 𝒜 dA d f (inclusion 𝒜 d a + inclusion 𝒜 d b * generator 𝒜 d) := by
    rw [map_add, map_add, differential_mul_sign (OddVariableExtension.grade 𝒜 d) D,
      differential_mul_sign (OddVariableExtension.grade 𝒜 d), hbase, hbase, hgen,
      oddExtensionDifferential_inclusion, oddExtensionDifferential_inclusion,
      oddExtensionDifferential_generator]
  ext x : 1
  exact inclusion_fst_add_inclusion_snd_mul_generator 𝒜 d x ▸ h x.fst x.snd

private theorem eq_evenPolynomialDifferential [IsGradedDerivation 𝒜 dA] [hd_even : Fact (Even d)]
    (hd : 0 < d) (f : A) (hf : f ∈ 𝒜 (d - 1))
    (D : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A)
    [IsGradedDerivation (EvenVariableAlgebra.grade 𝒜 d) D]
    [IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ) D]
    (hbase : ∀ x, D (coeffEmbedding x) = coeffEmbedding (dA x))
    (hgen : D (monomial 1 1) = coeffEmbedding f) : D = evenPolynomialDifferential 𝒜 dA f := by
  have := evenPolynomialDifferential_isGradedDerivation 𝒜 dA hd hf
  have := evenPolynomialDifferential_compatible 𝒜 dA γ hd hf
  have hT : monomial 1 (1 : A) ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) :=
    mem_positiveEvenPart_of_even _ d hd hd_even.out
      (by simpa only [one_mul] using monomial_one_mem_grade 𝒜 d 1)
  have hpow (n : ℕ) :
      D (monomial n (1 : A)) = evenPolynomialDifferential 𝒜 dA f (monomial n 1) := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact (hbase 1).trans (evenPolynomialDifferential_inclusion 𝒜 dA f 1).symm
    · rw [← evenVariableDividedPowerStructure_dpow_monomial_one 𝒜 γ d hd n,
        IsCompatibleWithDifferential.d_dpow hn hT, IsCompatibleWithDifferential.d_dpow hn hT, hgen,
        evenPolynomialDifferential_generator]
  ext x : 1
  induction x using EvenVariableAlgebra.induction_on with
  | zero => rw [map_zero, map_zero]
  | add n a y hy =>
    rw [map_add, map_add, hy, show monomial n a = coeffEmbedding a * monomial n 1 by simp,
      differential_mul_sign (EvenVariableAlgebra.grade 𝒜 d) D,
      differential_mul_sign (EvenVariableAlgebra.grade 𝒜 d), hbase, hpow,
      evenPolynomialDifferential_inclusion]

/-- Let $A$ be a differential graded algebra with divided powers. A cycle $f$ of degree $d - 1$
determines a unique differential on $A\langle T \rangle$, for a variable $T$ of odd degree $d$, that
extends the differential of $A$, maps $T$ to $f$ and is compatible with divided powers. -/
@[stacks 09PM "odd variable"]
theorem existsUnique_differential_oddVariableExtension
    [IsDifferentialGradedAlgebra 𝒜 dA] (hd : 0 < d) (hd_odd : Odd d) (f : A)
    (hf_grade : f ∈ 𝒜 (d - 1)) (hf_cycle : dA f = 0) :
    ∃! dExt : OddVariableExtension 𝒜 d →ₗ[R] OddVariableExtension 𝒜 d,
      IsDifferentialGradedAlgebra (OddVariableExtension.grade 𝒜 d) dExt ∧
        (∀ x : A, dExt (inclusion 𝒜 d x) = inclusion 𝒜 d (dA x)) ∧
        dExt (generator 𝒜 d) = inclusion 𝒜 d f ∧
        IsCompatibleWithDifferential (oddVariableDividedPowerStructure 𝒜 γ d hd hd_odd) dExt :=
  ⟨oddExtensionDifferential 𝒜 dA d f,
    ⟨oddExtensionDifferential_isDGA 𝒜 dA hd hd_odd hf_grade hf_cycle,
    oddExtensionDifferential_inclusion 𝒜 dA d f, oddExtensionDifferential_generator 𝒜 dA d f,
    oddExtensionDifferential_compatible 𝒜 dA γ hd hd_odd hf_grade⟩, fun D ⟨_, hbase, hgen, _⟩ ↦
    eq_oddExtensionDifferential 𝒜 dA d hd hd_odd f hf_grade D hbase hgen⟩

/-- Let $A$ be a differential graded algebra with divided powers. A cycle $f$ of degree $d - 1$
determines a unique differential on $A\langle T \rangle$, for a variable $T$ of even degree $d$,
that extends the differential of $A$, maps $T$ to $f$ and is compatible with divided powers. -/
@[stacks 09PM "even variable"]
theorem existsUnique_differential_evenVariableAlgebra
    [IsDifferentialGradedAlgebra 𝒜 dA] [Fact (Even d)] (hd : 0 < d) (f : A)
    (hf_grade : f ∈ 𝒜 (d - 1)) (hf_cycle : dA f = 0) :
    ∃! dExt : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A,
      IsDifferentialGradedAlgebra (EvenVariableAlgebra.grade 𝒜 d) dExt ∧
        (∀ x : A, dExt (coeffEmbedding x) = coeffEmbedding (dA x)) ∧
        dExt (monomial 1 1) = coeffEmbedding f ∧
        IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ) dExt :=
  ⟨evenPolynomialDifferential 𝒜 dA f, ⟨evenPolynomialDifferential_isDGA 𝒜 dA hd hf_grade hf_cycle,
    evenPolynomialDifferential_inclusion 𝒜 dA f, evenPolynomialDifferential_generator 𝒜 dA,
    evenPolynomialDifferential_compatible 𝒜 dA γ hd hf_grade⟩, fun D ⟨_, hbase, hgen, _⟩ ↦
    eq_evenPolynomialDifferential 𝒜 γ dA d hd f hf_grade D hbase hgen⟩

/-- Let $d_A$ be a graded derivation of $A$ compatible with divided powers. An element $f$ of degree
$d - 1$ determines a unique graded derivation of $A\langle T \rangle$, for a variable $T$ of odd
degree $d$, that extends $d_A$, maps $T$ to $f$ and is compatible with divided powers. -/
@[stacks 09PM "odd variable, as a graded derivation"]
theorem existsUnique_gradedDerivation_oddVariableExtension
    [IsGradedDerivation 𝒜 dA] (hd : 0 < d) (hd_odd : Odd d) (f : A)
    (hf_grade : f ∈ 𝒜 (d - 1)) :
    ∃! dExt : OddVariableExtension 𝒜 d →ₗ[R] OddVariableExtension 𝒜 d,
      IsGradedDerivation (OddVariableExtension.grade 𝒜 d) dExt ∧
        (∀ x : A, dExt (inclusion 𝒜 d x) = inclusion 𝒜 d (dA x)) ∧
        dExt (generator 𝒜 d) = inclusion 𝒜 d f ∧
        IsCompatibleWithDifferential (oddVariableDividedPowerStructure 𝒜 γ d hd hd_odd) dExt :=
  ⟨oddExtensionDifferential 𝒜 dA d f,
    ⟨oddExtensionDifferential_isGradedDerivation 𝒜 dA hd hd_odd hf_grade,
    oddExtensionDifferential_inclusion 𝒜 dA d f, oddExtensionDifferential_generator 𝒜 dA d f,
    oddExtensionDifferential_compatible 𝒜 dA γ hd hd_odd hf_grade⟩, fun D ⟨_, hbase, hgen, _⟩ ↦
    eq_oddExtensionDifferential 𝒜 dA d hd hd_odd f hf_grade D hbase hgen⟩

/-- Let $d_A$ be a graded derivation of $A$ compatible with divided powers. An element $f$ of degree
$d - 1$ determines a unique graded derivation of $A\langle T \rangle$, for a variable $T$ of even
degree $d$, that extends $d_A$, maps $T$ to $f$ and is compatible with divided powers. -/
@[stacks 09PM "even variable, as a graded derivation"]
theorem existsUnique_gradedDerivation_evenVariableAlgebra
    [IsGradedDerivation 𝒜 dA] [Fact (Even d)] (hd : 0 < d) (f : A)
    (hf_grade : f ∈ 𝒜 (d - 1)) :
    ∃! dExt : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A,
      IsGradedDerivation (EvenVariableAlgebra.grade 𝒜 d) dExt ∧
        (∀ x : A, dExt (coeffEmbedding x) = coeffEmbedding (dA x)) ∧
        dExt (monomial 1 1) = coeffEmbedding f ∧
        IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ) dExt :=
  ⟨evenPolynomialDifferential 𝒜 dA f,
    ⟨evenPolynomialDifferential_isGradedDerivation 𝒜 dA hd hf_grade,
    evenPolynomialDifferential_inclusion 𝒜 dA f, evenPolynomialDifferential_generator 𝒜 dA,
    evenPolynomialDifferential_compatible 𝒜 dA γ hd hf_grade⟩, fun D ⟨_, hbase, hgen, _⟩ ↦
    eq_evenPolynomialDifferential 𝒜 γ dA d hd f hf_grade D hbase hgen⟩

end DividedPowers.TateResolution
