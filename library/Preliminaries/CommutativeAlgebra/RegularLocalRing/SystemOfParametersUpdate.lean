/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/SystemOfParametersUpdate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters

/-!
# Replacing one member of a regular system of parameters

## Main definitions

* `IsRegularSystemOfParameters.basis`: the basis of `𝔪/𝔪²` given by a regular system of parameters.

## Main results

* A regular system of parameters `y` stays one when `y i` is replaced by an element of `𝔪` with
  nonzero coefficient at `y i` in this basis.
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
