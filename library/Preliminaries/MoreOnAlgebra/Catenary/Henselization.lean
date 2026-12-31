/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Catenary/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat

/-!
# Catenary rings and ring isomorphisms

A ring isomorphic to a catenary ring is catenary.

## Main results

* `DCAG.Catenary.isCatenary_of_ringEquiv`: the statement above.

## References

* [Heinzer, Rotthaus, and Wiegand, Corollary 2.3][Heinzer-Rotthaus-Wiegand]
* [Stacks Project, Tag 0C2F](https://stacks.math.columbia.edu/tag/0C2F)
-/

@[expose] public section

namespace DCAG.Catenary

/-- A ring isomorphic to a catenary ring is catenary. -/
theorem isCatenary_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : Ring.IsCatenary R) : Ring.IsCatenary S := by
  let f : PrimeSpectrum S ≃o PrimeSpectrum R := PrimeSpectrum.comapEquiv e.symm
  intro p q hpq
  exact DCAG.Catenary.SurjectiveImage.IsCatenaryAt.of_image f.toOrderEmbedding
    (by
      rw [show Set.range f.toOrderEmbedding = Set.univ from Set.range_eq_univ.2 f.surjective]
      exact Set.ordConnected_univ)
    (h (f p) (f q) (f.monotone hpq))

end DCAG.Catenary
