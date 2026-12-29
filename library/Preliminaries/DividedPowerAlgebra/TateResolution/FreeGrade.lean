/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/FreeGrade.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Uniqueness
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence

/-!
# Freeness of the homogeneous pieces of a one-variable extension

A Tate resolution is required to be free over the base ring in every degree. This file supplies
the base case and the two induction steps of that requirement for the tower of one-variable
extensions: the degree-zero algebra, the odd (exterior) extension, and the even (divided-power)
extension.

The two extensions have explicitly described homogeneous pieces, and the descriptions are what
the proofs use. For an odd variable of degree `d` the degree-`m` piece is `A_m ⊕ A_{m-d} T`, a
product of two homogeneous pieces of the coefficient algebra, with the second one replaced by
zero below degree `d`. For an even variable of degree `d > 0` the degree-`m` piece is
`A_m ⊕ A_{m-d} T ⊕ A_{m-2d} T⁽²⁾ ⊕ ⋯`, and positivity of `d` makes that sum finite: the
coefficient of `T⁽ⁿ⁾` is forced to vanish as soon as `n > m / d`. In both cases the piece is a
finite product of homogeneous pieces of the coefficient algebra, hence free whenever those are.

## Implementation notes

Freeness of the coefficient pieces is taken as an explicit hypothesis `∀ k, Module.Free R (Aᵢ k)`
rather than as an instance binder, because the index `k` at which it is used is computed from the
degree (`m - n * d`) and an instance binder over all `k` would be seated at the wrong index by
unification. Where Mathlib's product instances are needed the hypothesis is reseated as a named
local hypothesis, which instance search then picks up.

The coefficient module of the odd variable is the type synonym `TwistedModule`, whose `R`-module
structure is the one of the coefficient algebra, so a homogeneous piece of the coefficient algebra
and the submodule of `TwistedModule` spelled by the same term have the same subtype. Freeness is
transferred between them by `exact`, which checks the two module instances definitionally rather
than searching.

The even-variable index set is `Fin (m / d + 1)`, which needs `0 < d`: at `d = 0` the degree-`m`
piece is the whole extension and is a countable, not finite, product of copies of `A_m`. That is
not a restriction here, since a Tate resolution adjoins variables in positive degrees only.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

section Even

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

namespace EvenVariableAlgebra

/-- A coefficient of a homogeneous element lies in the shifted coefficient piece whenever the
shift is available. -/
public theorem coeff_mem_of_mem_grade {𝒜 : ℕ → Submodule R A} {d m : ℕ}
    {x : EvenVariableAlgebra A} (hx : x ∈ grade 𝒜 d m) {n : ℕ} (hn : n * d ≤ m) :
    x.coeff n ∈ 𝒜 (m - n * d) := by
  simpa [hn] using (mem_grade_iff 𝒜 d m x).mp hx n

end EvenVariableAlgebra

end Even

end DividedPowers.TateResolution

end
