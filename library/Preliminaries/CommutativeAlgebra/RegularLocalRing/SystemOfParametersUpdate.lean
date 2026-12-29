/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/SystemOfParametersUpdate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters

/-!
# Replacing one member of a regular system of parameters

A regular system of parameters `y 0, …, y (n-1)` of a local ring `R` is by definition a family
whose cotangent images are a basis of `𝔪/𝔪²`, so it carries a basis
(`IsRegularSystemOfParameters.basis`). If `z ∈ 𝔪` has a nonzero coefficient at `y i` in that
basis, then `y` with its `i`-th member replaced by `z` is again a regular system of parameters.

## Main definitions

* `IsRegularSystemOfParameters.basis`: the basis of `𝔪/𝔪²` given by the cotangent images of a
  regular system of parameters.

## Implementation notes

Independence is Mathlib's `LinearIndependent.update`, whose hypothesis asks for a non-zero-divisor
`r` and a `Finsupp` of coefficients with a non-zero-divisor entry at `i`; over the residue field
`r = 1` works and "non-zero-divisor" is "nonzero". Spanning is then automatic from
`LinearIndependent.span_eq_top_of_card_eq_finrank'`, since the cotangent space is
finite-dimensional of dimension `n`. The primed form is used so that `n = 0` is allowed.
-/

@[expose] public section

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}

namespace IsRegularSystemOfParameters

/-- The basis of the cotangent space `𝔪/𝔪²` given by the cotangent images of a regular system of
parameters. -/
noncomputable def basis {y : Fin n → maximalIdeal R} (hy : IsRegularSystemOfParameters y) :
    Module.Basis (Fin n) (ResidueField R) (CotangentSpace R) :=
  Module.Basis.mk hy.linearIndependent hy.span_eq_top.ge

/-- If a local ring has a regular system of parameters of length `n`, its cotangent space has
dimension `n` over the residue field. -/
theorem finrank_cotangentSpace {y : Fin n → maximalIdeal R}
    (hy : IsRegularSystemOfParameters y) :
    Module.finrank (ResidueField R) (CotangentSpace R) = n := by
  rw [Module.finrank_eq_card_basis hy.basis, Fintype.card_fin]

end IsRegularSystemOfParameters

end
