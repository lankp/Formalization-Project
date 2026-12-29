/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/FiniteTateResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Preliminaries.DividedPowerAlgebra.TateResolution.FiniteTateTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateColimitResolution
public import Preliminaries.Tags.StacksAttribute

/-! # Tate's resolution with finitely many generators in each degree

`library/Preliminaries/DividedPowerAlgebra/TateResolution/TateColimitResolution.lean` assembles the
*existence* half of Tag 09PN: every surjection `φ : R[xᵢ] → S` from a polynomial ring extends to a
Tate resolution. Its tower adjoins, in degree `n + 1`, one variable for **every** cycle of degree
`n`, so the resolution it produces is not degreewise finite.

This file assembles the last sentence of Tag 09PN — *if `R` is Noetherian and `R → S` is of finite
type, then `A` can be taken to have only finitely many generators in each degree* — out of the
degreewise finite tower of
`library/Preliminaries/DividedPowerAlgebra/TateResolution/FiniteTateTower.lean`. The construction is
the same as for the existence half and the four conditions are checked in the same way; the two
differences are that the base is `R[x₁, …, x_k]` with a **finite** generating family of `ker φ` as
the family of degree-zero cycles to be killed, and that exactness in each degree comes from
`DividedPowers.TateResolution.exists_finiteTateColimitDifferential_boundary_of_cycle`, which needs
the chosen families really to span — which over a Noetherian coefficient ring they do, by
`DividedPowers.TateResolution.hasFiniteSpanningCycles_finiteTateStage`.

The augmentation and its kernel are handled exactly as for the existence half, by the subring
trick: the elements all of whose homogeneous components have their boundary killed by the
augmentation form a subring — closure under multiplication being the Leibniz rule, with the Koszul
sign harmless because a factor of positive degree is killed outright — and that subring contains
the coefficients, the variables and all their divided powers, hence the whole colimit.

## Main definitions

* `DividedPowers.TateResolution.Resolution.polynomialIndices` — the index type of the variables of
  degree `i + 1` of a Tate resolution, with the resolution's own instances supplied. This is what
  "finitely many generators in each degree" is a statement about.

## Implementation notes

The index type of the variables of a presentation lies in the universe of the carrier, so the
variables of degree one are indexed by a subtype of the moved copy
`DividedPowers.TateResolution.resolutionCoefficientRing` of `R[xᵢ]` rather than of `R[xᵢ]` itself.
In `exists_finite_tateResolution` the variables of the presentation are indexed by `Fin k`, which
`DividedPowers.TateResolution.resolutionCoefficientRing` then moves into the universe of the
resolution; no `ULift` is visible in the statement.

Noetherianness is required of the *coefficient* ring `R[xᵢ]` rather than of `R`, which is what the
tower's finiteness argument uses; `exists_finite_tateResolution` discharges it from
`IsNoetherianRing R` and finiteness of the variable set by `MvPolynomial.isNoetherianRing`.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

attribute [local instance] TateDatum.dga TateDatum.compatible

/-- **The index type of the variables of degree `i + 1` of a Tate resolution.** The resolution
carries its ring, algebra, grading and graded-commutativity as *fields*, so the presentation it
also carries can only be projected with those supplied; this definition supplies them, and is what
the finiteness assertion of Tag 09PN — finitely many generators in each degree — is a statement
about. -/
public def Resolution.polynomialIndices {R : Type u} {S : Type v} {σ : Type w}
    [CommRing R] [CommRing S] [Algebra R S] {φ : MvPolynomial σ R →ₐ[R] S}
    (A : Resolution R S σ φ) (i : ℕ) : Type (max u v w) :=
  letI : Ring A.A := A.ring
  letI : Algebra R A.A := A.algebra
  letI : GradedAlgebra A.grade := A.graded
  letI : IsStrictlyGradedComm A.grade := A.strict
  A.polynomial.indices i

end DividedPowers.TateResolution

end
