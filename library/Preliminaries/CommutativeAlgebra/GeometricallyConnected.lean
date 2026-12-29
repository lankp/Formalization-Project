/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyConnected.Criteria
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected.Defs
public import Preliminaries.Tags.StacksAttribute

@[expose] public section

/-!
# Geometric connectedness of subalgebras, filtered unions and directed colimits

Let `k` be a field. A `k`-algebra `S` is *geometrically connected over `k`* if `Spec (K ⊗[k] S)`
is connected for every field extension `K/k`. Geometric connectedness passes to `k`-subalgebras,
is detected on finitely generated `k`-subalgebras, and is stable under directed colimits. Over a
separably closed field `k`, a `k`-algebra is geometrically connected if and only if its spectrum
is connected.

A connected space is nonempty, so the zero ring does not have connected spectrum.

## Main results

* `Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum`: over a separably closed
  field `k`, a `k`-algebra `R` is geometrically connected over `k` if and only if `Spec R` is
  connected.

## References

* [Stacks 037V](https://stacks.math.columbia.edu/tag/037V)
* [Stacks 037U](https://stacks.math.columbia.edu/tag/037U)
-/

@[expose] public section

universe u w v

open scoped TensorProduct

open scoped TensorProduct

namespace DCAG.RingTheory.SepClosedConnected

/-- Base change along an isomorphism of base rings does not change the spectrum: if
`algebraMap R A` is bijective, then `Spec (A ⊗[R] B)` is connected if and only if `Spec B` is. -/
private theorem connectedSpace_primeSpectrum_tensorProduct_iff (R : Type*) (A : Type*)
    (B : Type*) [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (h : Function.Bijective (algebraMap R A)) :
    ConnectedSpace (PrimeSpectrum (A ⊗[R] B)) ↔ ConnectedSpace (PrimeSpectrum B) :=
  (PrimeSpectrum.homeomorphOfRingEquiv
    ((Algebra.TensorProduct.congr (AlgEquiv.ofBijective (Algebra.ofId R A) h)
      (AlgEquiv.refl (R := R) (A₁ := B))).symm.trans
        (Algebra.TensorProduct.lid R B)).toRingEquiv).connectedSpace_iff

/-- **Geometric connectedness over a separably closed field.** Let `k` be a separably
algebraically closed field and let `R` be a `k`-algebra. Then `R` is geometrically connected
over `k` if and only if `Spec R` is connected. -/
@[stacks 037U]
public theorem _root_.Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum
    (k : Type u) (R : Type v) [Field k] [IsSepClosed k] [CommRing R] [Algebra k R] :
    Algebra.IsGeometricallyConnected k R ↔ ConnectedSpace (PrimeSpectrum R) := by
  rw [Algebra.isGeometricallyConnected_iff_forall_finite_separable]
  exact ⟨fun h ↦ (connectedSpace_primeSpectrum_tensorProduct_iff k k R
      (IsSepClosed.algebraMap_bijective k k)).mp (h k),
    fun h K _ _ _ _ ↦ (connectedSpace_primeSpectrum_tensorProduct_iff k K R
      (IsSepClosed.algebraMap_bijective k K)).mpr h⟩

end DCAG.RingTheory.SepClosedConnected

