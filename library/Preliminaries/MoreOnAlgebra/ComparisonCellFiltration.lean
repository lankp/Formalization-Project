/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/ComparisonCellFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.ExhaustiveCellFiltration
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenUniversalProperty
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorKoszulCompatibility
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.DifferentialGradedAlgebra.Module.Restriction
public import Preliminaries.MoreOnAlgebra.Cone
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorKoszulDga
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionLeibniz
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleOfTensor
public import Preliminaries.DifferentialGradedAlgebra.Opposite
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.EvaluationAtOne
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleRepresents
public import Preliminaries.DifferentialGradedAlgebra.TensorProduct
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorAlgebraGrading
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorFreeDividedPowers
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDifferential
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Preliminaries.MoreOnAlgebra.Semilinear
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Algebra.DirectSum.Finsupp
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra
public import Preliminaries.DifferentialGradedAlgebra.Module.CohomologyEndomorphism
public import Preliminaries.DifferentialGradedAlgebra.DifferentialGraded.HomRepresentation
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorAlgebraComparison
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Preliminaries.DifferentialGradedAlgebra.Module.GradedCellFiltration

/-!
# `R⟨x, z, u⟩` is graded free over `K_N` on the divided-power monomials `u⁽ᵐ⁾`

Let `f` be an element of a commutative ring `R` and let `N ≥ t ≥ 1`. The comparison algebra
`B_{N,t} = R⟨x, z, u⟩` of Tag 0GZ7 is the divided-power polynomial algebra in the even generator
`u` over its odd part `R⟨x, z⟩`, so as a graded module it is the direct sum over `m ∈ ℕ` of
copies of `R⟨x, z⟩`, the `m`-th copy being the multiples of the divided-power monomial `u⁽ᵐ⁾`.
The Koszul algebra `K_N = R⟨z⟩` acts through `κ : K_N → B_{N,t}`, which lands in the odd part,
so the decomposition is one of graded `K_N`-modules; and the differential is lower triangular
for it, since `d u⁽ᵐ⁾ = (z - f^{N-t} x) u⁽ᵐ⁻¹⁾` lowers the divided-power degree by exactly one.

This file records the decomposition as an instance of
`DifferentialGradedModule.ExhaustiveCellData` and concludes that `B_{N,t}`, as a left
differential graded `K_N`-module, is orthogonal on the left to the acyclic modules. The graded
pieces are the shifts of the odd part `R⟨x, z⟩` by `2 m`, which is the cohomological degree of
`u⁽ᵐ⁾`, and their orthogonality is
`Koszul.leftOrthogonal_acyclic_shift_comparisonOddRestrictedModule`.

The decomposition is infinite and no finite one exists: the differential takes the `m`-th piece
strictly into the `(m-1)`-st, so the pieces form a strictly descending chain of infinite length,
while the filtration by the degree in `x` is triangular in neither direction because
`d x = f^t` is nonzero. This is why the criterion used is the unbounded one.

## Implementation notes

The underlying graded module of a graded opposite algebra is opaque, reachable only through the
linear equivalence `DifferentialGradedAlgebra.Opposite.equiv`, so every statement below is proved
by pushing it across that equivalence to the corresponding statement about `B_{N,t}` and
`R⟨x, z⟩` themselves. The three compatibilities then come down to three facts about divided-power
polynomials: the homogeneous pieces are cut out coefficientwise, multiplication by a constant
acts coefficientwise, and the differential is `d aₙ ± aₙ₊₁ c` on the coefficient of `T⁽ⁿ⁾`.

Everything is stated for the graded opposite *algebra* rather than for the restricted *module*,
with the two identified only when the cell data is assembled. The right action of the graded
opposite of `K_N` on `B_{N,t}` is by definition multiplication by the image of the scalar, and
the differential of the `m`-th graded piece is by definition `(-1)^(2 m)` times that of the odd
part, so the fields of `DifferentialGradedModule.ExhaustiveCellData` are filled by the
algebra-level statements verbatim.

*Where the signs cancel.* For a scalar of degree `α` and an element of degree `n`, the graded
opposite algebra multiplies with the sign `(-1)^(n α)`, while on the coefficient of `u⁽ᵐ⁾`, which
has degree `n + 2 m`, the same multiplication carries `(-1)^((n + 2 m) α)`. The two differ by
`(-1)^(2 m α) = 1`. The shifted differential carries `(-1)^(2 m) = 1` for the same reason.

## References

* [Stacks Project, Tag 0GZ7](https://stacks.math.columbia.edu/tag/0GZ7)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI), adjoining an even
  divided-power variable.
* [Stacks Project, Tag 09JG](https://stacks.math.columbia.edu/tag/09JG), the graded opposite
  algebra.
* [Stacks Project, Tag 09KM](https://stacks.math.columbia.edu/tag/09KM), orthogonality to the
  acyclic modules.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum ExteriorAlgebra

universe u v

namespace DividedPowers.TateResolution

namespace EvenVariableAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- **Multiplication by a constant is coefficientwise.** The divided-power rule
`T⁽⁰⁾ T⁽ᵐ⁾ = T⁽ᵐ⁾` carries no binomial coefficient, so a constant multiplies each coefficient
without mixing them. -/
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

end
