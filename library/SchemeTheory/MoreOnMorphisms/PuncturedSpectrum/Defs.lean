/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PuncturedSpectrum/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute

/-!
# The punctured spectrum of a local ring

The *punctured spectrum* of a local ring `A` is the open complement of the closed point in
`Spec A`, as an object of `(Spec (.of A)).Opens`, so that it carries an open subscheme structure.

## Main definitions

* `DCAG.puncturedSpectrum` is the open complement of the closed point in the spectrum of a
  local ring.

## Implementation notes

The closed point of `Spec A` is `IsLocalRing.closedPoint A`, and its singleton is closed because
the maximal ideal is maximal, so the complement is open with no Noetherian hypothesis.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing

universe u

namespace DCAG

/-- The punctured spectrum of a local ring, obtained by removing its unique closed point. -/
def puncturedSpectrum (A : Type u) [CommRing A] [IsLocalRing A] : (Spec (.of A)).Opens :=
  ⟨({IsLocalRing.closedPoint A} : Set (PrimeSpectrum A))ᶜ,
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
      (IsLocalRing.maximalIdeal.isMaximal A)).isOpen_compl⟩

end DCAG
