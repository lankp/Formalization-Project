/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralApproximation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite subalgebras of an integral algebra

## Main results

* `DCAG.RingTheory.IntegralApproximation.moduleFinite_adjoin_finset`

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public section

namespace DCAG.RingTheory.IntegralApproximation

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A finitely generated subalgebra of an integral `R`-algebra is a finite `R`-module. -/
@[ega "0 1.0.5"]
theorem moduleFinite_adjoin_finset [Algebra.IsIntegral R S] (s : Finset S) :
    Module.Finite R (Algebra.adjoin R (s : Set S)) :=
  Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet
    fun x _ ↦ Algebra.IsIntegral.isIntegral x

end DCAG.RingTheory.IntegralApproximation
