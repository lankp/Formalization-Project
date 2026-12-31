/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/IrreducibleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.MoreOnMorphisms.ReducedLocus

/-!
# The geometrically irreducible fibre locus

## Main results

* `Algebra.geometricallyIrreducibleFibreLocus_eq_fibreLocus`: it is the fibre locus of the property
  that the spectrum is irreducible.
* `Algebra.irreducibleSpace_primeSpectrum_congr`: this property is invariant under isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat Topology
open scoped TensorProduct

universe u

namespace Algebra

/-- The geometrically irreducible fibre locus is the fibre locus of the property that the spectrum
is irreducible. -/
theorem geometricallyIrreducibleFibreLocus_eq_fibreLocus (A C : Type u) [CommRing A] [CommRing C]
    [Algebra A C] :
    geometricallyIrreducibleFibreLocus A C =
      fibreLocus A C (fun R _ ↦ IrreducibleSpace (PrimeSpectrum R)) := rfl

/-- Irreducibility of the spectrum of a ring is invariant under isomorphisms. -/
theorem irreducibleSpace_primeSpectrum_congr {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IrreducibleSpace (PrimeSpectrum R) ↔ IrreducibleSpace (PrimeSpectrum S) :=
  (PrimeSpectrum.homeomorphOfRingEquiv e).irreducibleSpace_iff

end Algebra
