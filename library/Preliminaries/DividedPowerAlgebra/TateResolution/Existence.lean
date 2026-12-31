/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra

/-!
# Tate resolutions

A Tate resolution of an algebra $S$ along $\varphi : R[x_i] \to S$ is a differential graded
algebra with divided powers and part $R[x_i]$ of degree $0$, a graded divided power polynomial
algebra over $R[x_i]$ and free over $R$ in every degree, with a quasi-isomorphism to $S$ that
extends $\varphi$.

## Main definitions

* `DividedPowers.TateResolution.Resolution`: a Tate resolution.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

/-- A resolution of $S$ along $\varphi : R[x_i] \to S$ by a differential graded algebra with divided
powers that is free over $R$ in every degree and has part $R[x_i]$ of degree $0$. -/
structure Resolution
    (R : Type u) (S : Type v) (σ : Type w)
    [CommRing R] [CommRing S] [Algebra R S]
    (φ : MvPolynomial σ R →ₐ[R] S) where
  /-- The underlying type. -/
  A : Type (max u v w)
  /-- Its ring structure. -/
  ring : Ring A
  /-- Its algebra structure over $R$. -/
  algebra : letI : Ring A := ring; Algebra R A
  /-- Its homogeneous parts. -/
  grade : letI : Ring A := ring; letI : Algebra R A := algebra;
    ℕ → Submodule R A
  /-- They form a grading. -/
  graded : letI : Ring A := ring; letI : Algebra R A := algebra;
    GradedAlgebra grade
  /-- They are free over $R$. -/
  free : letI : Ring A := ring; letI : Algebra R A := algebra;
    ∀ n : ℕ, Module.Free R (grade n)
  /-- The algebra is strictly graded commutative. -/
  strict : letI : Ring A := ring; letI : Algebra R A := algebra;
    letI : GradedAlgebra grade := graded;
    IsStrictlyGradedComm grade
  /-- Its divided powers. -/
  gamma : letI : Ring A := ring; letI : Algebra R A := algebra;
    letI : GradedAlgebra grade := graded;
    letI : IsStrictlyGradedComm grade := strict;
    DividedPowerStructure grade
  /-- Its differential. -/
  differential : letI : Ring A := ring; letI : Algebra R A := algebra;
    A →ₗ[R] A
  /-- It makes the algebra a differential graded algebra. -/
  dga : letI : Ring A := ring; letI : Algebra R A := algebra;
    letI : GradedAlgebra grade := graded;
    IsDifferentialGradedAlgebra grade differential
  /-- It is compatible with the divided powers. -/
  compatible : letI : Ring A := ring; letI : Algebra R A := algebra;
    letI : GradedAlgebra grade := graded;
    letI : IsStrictlyGradedComm grade := strict;
    IsCompatibleWithDifferential gamma differential
  /-- The homomorphism from $R[x_i]$. -/
  coefficient : letI : Ring A := ring; letI : Algebra R A := algebra;
    MvPolynomial σ R →ₐ[R] A
  /-- The augmentation. -/
  augmentation : letI : Ring A := ring; letI : Algebra R A := algebra;
    A →ₐ[R] S
  /-- The algebra is a graded divided power polynomial algebra over $R[x_i]$. -/
  polynomial : letI : Ring A := ring; letI : Algebra R A := algebra;
    letI : GradedAlgebra grade := graded;
    letI : IsStrictlyGradedComm grade := strict;
    GradedDividedPowerPolynomial grade gamma coefficient
  /-- The augmentation is surjective. -/
  augmentation_surjective : Function.Surjective augmentation
  /-- The part of degree $0$ is $R[x_i]$. -/
  degree_zero : ∀ a : A, a ∈ grade 0 ↔ ∃ p : MvPolynomial σ R, coefficient p = a
  /-- The augmentation extends $\varphi$. -/
  augmentation_coefficient : augmentation.comp coefficient = φ
  /-- The augmentation vanishes in positive degrees. -/
  augmentation_positive : ∀ (n : ℕ) (a : A), 0 < n → a ∈ grade n →
    augmentation a = 0
  /-- The augmentation vanishes at boundaries. -/
  augmentation_differential : ∀ a : A, augmentation (differential a) = 0
  /-- The elements of degree $0$ in the kernel of the augmentation are boundaries. -/
  exact_zero : ∀ a : A, a ∈ grade 0 → augmentation a = 0 →
    ∃ b : A, b ∈ grade 1 ∧ differential b = a
  /-- The cycles of positive degree are boundaries. -/
  exact_positive : ∀ (n : ℕ) (a : A), 0 < n → a ∈ grade n →
    differential a = 0 → ∃ b : A, b ∈ grade (n + 1) ∧ differential b = a

/-- The index set of the variables of degree $i + 1$ of a Tate resolution. -/
def Resolution.polynomialIndices {R : Type u} {S : Type v} {σ : Type w}
    [CommRing R] [CommRing S] [Algebra R S] {φ : MvPolynomial σ R →ₐ[R] S}
    (A : Resolution R S σ φ) (i : ℕ) : Type (max u v w) :=
  letI : Ring A.A := A.ring
  letI : Algebra R A.A := A.algebra
  letI : GradedAlgebra A.grade := A.graded
  letI : IsStrictlyGradedComm A.grade := A.strict
  A.polynomial.indices i

end DividedPowers.TateResolution
