/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.DGA.ZerothHomologyModule
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFreeLift
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFreeOrthogonal
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDifferentials
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZero
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.MixedDegreeConstruction

/-!
# Examples: semi-free modules, zeroth homology and Γ-derivations

The hypotheses of the results on semi-free differential graded modules [Avr98, §1.3] and on
Γ-derivations of graded divided power polynomial algebras [Avr98, §6.2] are satisfiable.

* The regular module of a differential graded algebra `B` vanishing in positive (cohomological)
  degrees is semi-free, with the basis `{1}`.  For a nonzero commutative ring `R` in degree zero
  this is a nonzero semi-free module over an algebra vanishing in positive degrees, to which
  `DifferentialGradedModule.IsSemiFree.homotopic_zero_of_acyclic`,
  `DifferentialGradedModule.IsSemiFree.exists_comp_eq` and
  `DifferentialGradedModule.IsSemiFree.bijective_comp_of_quasiIso` apply.
* For a commutative ring `R` in degree zero with zero differential, the acyclicity in positive
  degrees holds and the augmentation `R → H₀(R)` of
  `DividedPowers.TateResolution.zerothHomologyMk` is bijective: the zeroth homology is `R`.
* Over every commutative ring there is a graded divided power polynomial algebra with a variable
  (AxiomMath's `DividedPowers.TateResolution.exists_gradedDividedPowerPolynomial`, Stacks
  Tag 09PN), and on every nonzero such algebra with a variable `x` the universal Γ-derivation is
  a Γ-derivation with a nonzero value `dx` at `x`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3, §6.2.

## Tags

differential graded module, semi-free, divided powers, derivation
-/

public section

universe u v

open CategoryTheory DifferentialGradedModule DividedPowers.TateResolution

/-! ### Semi-free modules -/

/-- The regular module of a differential graded algebra vanishing in positive degrees is
semi-free: it is bounded above and `{1}` is a basis of homogeneous elements. -/
example {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, v} R)
    (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) : (regularModule B).IsSemiFree := by
  refine ⟨⟨0, hB⟩, PUnit, fun _ ↦ 0, fun _ ↦ (1 : B.A),
    fun _ ↦ SetLike.one_mem_graded B.grading, ?_⟩
  have h (c : PUnit.{v + 1} →₀ B.A) :
      (c.sum fun _ a ↦ MulOpposite.op a • (1 : B.A)) = c PUnit.unit := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ by rw [MulOpposite.op_zero, zero_smul],
      Fintype.sum_unique, op_smul_eq_mul, one_mul]
  refine ⟨fun c c' hc ↦ Finsupp.ext fun i ↦ ?_, fun a ↦ ⟨Finsupp.single PUnit.unit a, ?_⟩⟩
  · exact ((h c).symm.trans hc).trans (h c')
  · exact (h _).trans Finsupp.single_eq_same

/-- A nonzero commutative ring `R`, in degree zero with zero differential, is a differential
graded algebra vanishing in positive degrees whose regular module is nonzero. -/
example (R : Type u) [CommRing R] [Nontrivial R] :
    (∀ k : ℤ, 0 < k →
      (regradedDifferentialGradedAlgebra (degreeZeroGrade R R) (0 : R →ₗ[R] R)).grading k = ⊥) ∧
      Nontrivial
        (regularModule (regradedDifferentialGradedAlgebra (degreeZeroGrade R R) 0)).M :=
  ⟨fun _ hk ↦ cohomologicalGrade_of_pos _ hk, inferInstanceAs (Nontrivial R)⟩

/-! ### The zeroth homology -/

/-- A commutative ring in degree zero with zero differential is acyclic in positive degrees. -/
example (R : Type u) [CommRing R] (m : ℕ) (a : R) (hm : 0 < m) (ha : a ∈ degreeZeroGrade R R m)
    (_ : (0 : R →ₗ[R] R) a = 0) :
    ∃ b ∈ degreeZeroGrade R R (m + 1), (0 : R →ₗ[R] R) b = a :=
  ⟨0, zero_mem _, (eq_zero_of_mem_degreeZeroGrade R R hm.ne' ha).symm⟩

/-- The zeroth homology of a commutative ring `R` in degree zero with zero differential is `R`:
the augmentation `R → H₀(R)` is bijective. -/
example (R : Type u) [CommRing R] :
    Function.Bijective (zerothHomologyMk (degreeZeroGrade R R) (0 : R →ₗ[R] R)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, zerothHomologyMk_surjective⟩
  obtain ⟨b, -, hb⟩ :=
    (zerothHomologyMk_eq_zero_iff_of_mem (mem_degreeZeroGrade_zero R R a)).1 ha
  exact hb.symm

/-! ### Γ-derivations -/

section GammaDerivation

variable {R : Type u} {P : Type u} {A : Type u} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

/-- On a nonzero graded divided power polynomial algebra with a variable `x`, the universal
Γ-derivation is a Γ-derivation of degree zero whose value `dx` at `x` is not zero. -/
example [Nontrivial A] (G : GradedDividedPowerPolynomial 𝒜 γ ι) (j : G.Variable) :
    G.IsGammaDerivation G.gammaDifferentialsGrade 0 G.universalGammaDerivation ∧
      G.universalGammaDerivation (G.generator j) ≠ 0 :=
  ⟨G.isGammaDerivation_universalGammaDerivation, by
    rw [G.universalGammaDerivation_generator]
    exact Finsupp.single_ne_zero.2 one_ne_zero⟩

end GammaDerivation

/-- Over a nonzero commutative ring `R` there is a nonzero graded divided power polynomial algebra
with at least one variable. -/
example (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (ringA : Ring A),
      letI : Ring A := ringA
      ∃ algebraA : Algebra R A,
        letI : Algebra R A := algebraA
        ∃ (𝒜 : ℕ → Submodule R A) (gradedA : GradedAlgebra 𝒜),
          letI : GradedAlgebra 𝒜 := gradedA
          ∃ strictA : IsStrictlyGradedComm 𝒜,
            letI : IsStrictlyGradedComm 𝒜 := strictA
            ∃ (γ : DividedPowerStructure 𝒜) (ι : R →ₐ[R] A)
              (G : GradedDividedPowerPolynomial 𝒜 γ ι), Nonempty G.Variable ∧ Nontrivial A := by
  obtain ⟨A, ringA, algebraA, 𝒜, gradedA, strictA, γ, ι, h, hidx⟩ :=
    exists_gradedDividedPowerPolynomial.{u, u, u} (R := R) R fun _ ↦ PUnit
  refine ⟨A, ringA, algebraA, 𝒜, gradedA, strictA, γ, ι,
    { indices := h.indices
      generator := h.generator
      generator_mem := h.generator_mem
      coefficient_mem := h.coefficient_mem
      coefficient_injective := h.coefficient_injective
      finite_support := h.finite_support
      successor := fun S j hj ↦
        letI : DecidableEq (Σ n : ℕ, h.indices n) := Classical.decEq _
        h.successor S (insert j S) j hj fun _ ↦ Finset.mem_insert },
    ⟨⟨0, (congrFun hidx 0).mpr PUnit.unit⟩⟩, h.coefficient_injective.nontrivial⟩
