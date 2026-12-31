/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheafEuler/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Rational polynomials and their values at integral tuples

A polynomial over `ℚ`, in any set of variables, is determined by its values at integral tuples. So
a numerical polynomial, such as the Euler characteristic of the twists of a coherent module by
invertible modules, has only one representation by a polynomial over `ℚ`.

## Main results

* `MvPolynomial.eq_of_eval_intCast`: a polynomial over `ℚ` is determined by its values at
  integral tuples.
-/

public section

namespace MvPolynomial

/-- Two polynomials over `ℚ`, in any set of variables, are equal if they have the same values at all
integral tuples. See also [SGA, 6 V 2.6]. -/
theorem eq_of_eval_intCast {σ : Type*} {P Q : MvPolynomial σ ℚ}
    (h : ∀ n : σ → ℤ, eval (fun i ↦ (n i : ℚ)) P = eval (fun i ↦ (n i : ℚ)) Q) : P = Q := by
  refine funext_set (fun _ ↦ Set.range ((↑) : ℤ → ℚ))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ ?_
  choose n hn using fun i ↦ hx i (Set.mem_univ i)
  obtain rfl : x = fun i ↦ ((n i : ℤ) : ℚ) := _root_.funext fun i ↦ (hn i).symm
  exact h n

end MvPolynomial
