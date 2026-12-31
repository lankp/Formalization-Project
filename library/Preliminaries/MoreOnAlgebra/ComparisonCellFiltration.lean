/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/ComparisonCellFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleOfTensor
public import Preliminaries.DifferentialGradedAlgebra.Module.CohomologyEndomorphism
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorAlgebraComparison
public import Preliminaries.DifferentialGradedAlgebra.Module.ExhaustiveCellFiltration
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModule
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleRepresents
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorFreeDividedPowers
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorKoszulDga
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomDifferential
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDifferential
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.SignRule

/-!
# Multiplication by a constant in a divided power algebra

In the algebra obtained by adjoining an even divided power variable `T` to a graded algebra `A`, the
multiplication by an element of `A` acts on each coefficient.

## Main results

* `DividedPowers.TateResolution.EvenVariableAlgebra.coeff_coeffEmbedding_mul`: the statement above.

## References

* [Stacks Project, Tag 0GZ7](https://stacks.math.columbia.edu/tag/0GZ7)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public noncomputable section

universe u v

namespace DividedPowers.TateResolution

namespace EvenVariableAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- The coefficient of `T⁽ⁿ⁾` in `a y` is the product of `a` with that in `y`. -/
theorem coeff_coeffEmbedding_mul (a : A) (y : EvenVariableAlgebra A) (n : ℕ) :
    (coeffEmbedding a * y).coeff n = a * y.coeff n := by
  classical
  induction y using induction_on with
  | zero => simp
  | add k b y hy =>
      have hstep : coeffEmbedding a * (monomial k b + y)
          = monomial k (a * b) + coeffEmbedding a * y := by
        rw [mul_add, coeffEmbedding_apply, monomial_mul_monomial]
        simp
      rw [hstep, coeff_add, Finsupp.add_apply, hy, coeff_add, Finsupp.add_apply,
        coeff_monomial, coeff_monomial, mul_add]
      congr 1
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp

end EvenVariableAlgebra

end DividedPowers.TateResolution
