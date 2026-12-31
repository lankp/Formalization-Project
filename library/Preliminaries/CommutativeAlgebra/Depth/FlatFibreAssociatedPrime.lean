/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/FlatFibreAssociatedPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange

/-!
# Associated primes as annihilators of elements

## Main results

* `DCAG.Depth.isAssociatedPrimeStacks_iff_mem_associatedPrimes`: over a Noetherian ring, a prime is
  the annihilator of an element of `M` if and only if it is in `associatedPrimes R M`.
-/

@[expose] public section

namespace DCAG.Depth

open IsLocalRing RingTheory.Sequence
open scoped TensorProduct

/-- Over a Noetherian ring, a prime is the annihilator of an element of `M` if and only if it is an
associated prime of `M`. -/
theorem isAssociatedPrimeStacks_iff_mem_associatedPrimes {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] (p : Ideal R) :
    IsStrictlyAssociatedPrime R M p ↔ p ∈ associatedPrimes R M := by
  change _ ↔ IsAssociatedPrime p M
  rw [isAssociatedPrime_iff]
  constructor <;> rintro ⟨hp, m, hm⟩ <;> refine ⟨hp, m, ?_⟩
  · ext r
    rw [← hm, Submodule.mem_colon_singleton, Submodule.mem_colon_span_singleton]
  · ext r
    rw [hm, Submodule.mem_colon_span_singleton, Submodule.mem_colon_singleton]

end DCAG.Depth
