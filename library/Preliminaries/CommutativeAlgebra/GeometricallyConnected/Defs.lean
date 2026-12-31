/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyConnected/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Geometrically connected algebras

## Main definitions

* `Algebra.IsGeometricallyConnected`: an algebra `S` over a field `k` is *geometrically connected*
  if `Spec (K ⊗[k] S)` is connected for every field extension `K/k` in the universe of `k`.

## References

* [Stacks 037T](https://stacks.math.columbia.edu/tag/037T)
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Algebra

/-- A `k`-algebra `S` over a field `k` is *geometrically connected over `k`* if for every field
extension `K/k` the spectrum of `K ⊗[k] S` is connected. -/
@[stacks 037T]
class IsGeometricallyConnected (k : Type u) (S : Type v) [Field k] [CommRing S]
    [Algebra k S] : Prop where
  /-- For every field extension `K/k`, the spectrum of `K ⊗[k] S` is a connected space. -/
  connectedSpace_primeSpectrum_tensorProduct (K : Type u) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[k] S))

end Algebra
