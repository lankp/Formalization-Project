/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheafEuler/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.KrullDimension
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.Varieties.EulerChar.EulerCharacteristic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Twists by invertible modules and their Euler characteristics

For a proper scheme `X` over a field `k`, a coherent `𝒪_X`-module `F` and invertible modules
`L₁, …, L_r`, this file defines the twists `F ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_r^{⊗ n_r}` and the assertion that
the function

`(n₁, …, n_r) ↦ χ(X, F ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_r^{⊗ n_r})`

is a numerical polynomial of total degree at most `dim Supp F`.

## Main results

* `MvPolynomial.eq_of_eval_intCast`: a polynomial over `ℚ` is determined by its values at
  integral tuples.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MvPolynomial

/-- A rational polynomial is determined by its values at integral tuples. -/
@[sga "6 V 2.6" "partial"]
theorem eq_of_eval_intCast {σ : Type*} {P Q : MvPolynomial σ ℚ}
    (h : ∀ n : σ → ℤ, eval (fun i ↦ (n i : ℚ)) P = eval (fun i ↦ (n i : ℚ)) Q) : P = Q := by
  refine funext_set (fun _ ↦ Set.range ((↑) : ℤ → ℚ))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ ?_
  choose n hn using fun i ↦ hx i (Set.mem_univ i)
  obtain rfl : x = fun i ↦ ((n i : ℤ) : ℚ) := _root_.funext fun i ↦ (hn i).symm
  exact h n

end MvPolynomial

end
