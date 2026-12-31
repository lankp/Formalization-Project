/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LogPoles/EquationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.DeRham.WeightComparison
public import Preliminaries.CommutativeAlgebra.DeRham.LogPolesComplex

/-!
# The logarithmic differential is multiplicative in the unit

## Main results

* `DCAG.LogPoles.dlogUnit_mul`: `dlog (u v) = dlog u + dlog v`.

## References

* [Stacks Project, Tag 0FMW](https://stacks.math.columbia.edu/tag/0FMW)
-/

@[expose] public noncomputable section

open CategoryTheory KaehlerDifferential

universe u

namespace DCAG.LogPoles

/-! ### The change of equation is multiplicative in the unit -/

section Unit

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-- **`dlog` is multiplicative**: `dlog (u v) = dlog u + dlog v` for units `u`, `v` of `R`.  This
is the Leibniz rule `d(u v) = u dv + v du` divided by `u v`. -/
theorem dlogUnit_mul (u v : Rˣ) :
    dlogUnit A (u * v) = dlogUnit A u + dlogUnit A v := by
  have key : ∀ a b : Rˣ, (↑(a * b)⁻¹ : R) * (a : R) = (↑b⁻¹ : R) := by
    intro a b; rw [← Units.val_mul]; congr 1; group
  have h1 := key u v
  have h2 : (↑(u * v)⁻¹ : R) * (v : R) = (↑u⁻¹ : R) := by
    rw [mul_comm u v]; exact key v u
  have hl := (KaehlerDifferential.D A R).leibniz (u : R) (v : R)
  rw [dlogUnit, dlogUnit, dlogUnit, Units.val_mul, hl, smul_add, smul_smul, smul_smul, h1, h2]
  exact add_comm _ _

end Unit

end DCAG.LogPoles

end
