/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein

/-!
# Isomorphic local rings are Gorenstein together

Let `A` and `B` be isomorphic Noetherian local rings.  Then `A` is Gorenstein if and only if `B` is.

## Main results

* `DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff`: the statement above.

## References

* [Stacks Project, Tag 0DW7](https://stacks.math.columbia.edu/tag/0DW7)
* [Stacks Project, Tag 0BJL](https://stacks.math.columbia.edu/tag/0BJL)
-/

@[expose] public section

universe u

namespace DCAG.Duality

/-- Let `A` and `B` be isomorphic Noetherian local rings. Then `A` is Gorenstein if and only if `B`
is. -/
theorem isGorensteinLocalRing_ringEquiv_iff {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) :
    Dualizing.IsGorensteinLocalRing A ↔ Dualizing.IsGorensteinLocalRing B :=
  ⟨Dualizing.isGorensteinLocalRing_of_ringEquiv e.symm,
    Dualizing.isGorensteinLocalRing_of_ringEquiv e⟩

end DCAG.Duality
