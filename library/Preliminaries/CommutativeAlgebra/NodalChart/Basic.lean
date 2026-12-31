/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NodalChart/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The ring `R[x, y]/(xy - h)`

For a discrete valuation ring `R` with uniformizer `π` and `h = πⁿ` this is the coordinate ring of
the standard model of a node. A map of `R`-algebras from it is a pair of elements with product `h`.
If `R` is a unique factorization domain and `h ≠ 0`, then `xy - h` is prime and the ring is a
domain.

## Main definitions

* `DCAG.nodalEquation`: the polynomial `xy - h`.
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace DCAG

variable {R : Type u} [CommRing R]

/-- The *nodal equation* `xy - h` in the polynomial ring `R[x, y]`. -/
def nodalEquation (R : Type u) [CommRing R] (h : R) : MvPolynomial (Fin 2) R :=
  X 0 * X 1 - C h

/-- The nodal equation, written out. -/
theorem nodalEquation_def (h : R) :
    nodalEquation R h = X 0 * X 1 - C h := rfl

end DCAG
