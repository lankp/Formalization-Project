/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOnSpaces.DeRham.LogPoles.EquationDescent
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.TorusForm.Character

/-!
# The invariant form of a torus

## Main definitions

* `DCAG.Toric.dlogCharacter`: their logarithmic differentials.
* `DCAG.Toric.torusForm`: the form $β$.
-/

@[expose] public section

open Module AddMonoidAlgebra
open DCAG.LogPoles

universe u

namespace DCAG.Toric

variable (k K : Type u) [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
variable [Algebra k K]

/-- **Definition 5.1** (`def:dlog`), on characters: the logarithmic differential
$\operatorname{dlog} χ^u = (χ^u)^{-1} d χ^u$, as a homomorphism from `M` to $Ω_{K/k}$.  It is
`DCAG.LogPoles.dlogUnit` on the units $χ^u$. -/
@[paper Lan26n "def:dlog" "on characters"]
noncomputable def dlogCharacter : M →+ Ω[K⁄k] :=
  AddMonoidHom.mk' (fun u ↦ dlogUnit k (character k K u)) fun u v ↦ by
    rw [character_add, dlogUnit_mul]

attribute [paper Lan26n "def:dlog"] dlogUnit

variable {d : ℕ}

/-- **Notation 5.2** (`not:torus`): the form
$β = \operatorname{dlog} χ^{u_1} ∧ … ∧ \operatorname{dlog} χ^{u_d}$ of the torus, for a basis
$u_1, …, u_d$ of `M`.

Source statement: "Let $u_1, \ldots, u_d$ be a basis of $\operatorname{X}^\ast(T)$. [...] the form
$\beta_T := \operatorname{dlog} \chi^{u_1} \wedge \cdots \wedge \operatorname{dlog} \chi^{u_d}$ is a
basis of the vector space $\Omega^d_{k(T)/k}$ over $k(T)$. [...] another basis of
$\operatorname{X}^\ast(T)$ gives the form $\beta_T$ or $-\beta_T$."

The two claims are `torusForm_ne_zero` with `exists_smul_torusForm`, and
`torusForm_eq_or_eq_neg`. -/
@[paper Lan26n "not:torus" "the form of the torus"]
noncomputable def torusForm (b : Basis (Fin d) ℤ M) : ⋀[K]^d Ω[K⁄k] :=
  exteriorPower.ιMulti K d fun i ↦ dlogUnit k (character k K (b i))

end DCAG.Toric
