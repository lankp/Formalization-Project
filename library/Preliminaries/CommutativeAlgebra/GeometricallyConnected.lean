/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected.Criteria

/-!
# Geometrically connected algebras

An algebra `S` over a field `k` is geometrically connected if `Spec (K ⊗[k] S)` is connected for
every field extension `K/k`. This passes to subalgebras and directed colimits and may be checked on
the finitely generated subalgebras.

## Main results

* `Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum`: over a separably closed field
  an algebra is geometrically connected if and only if its spectrum is connected.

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

/-- Let `k` be a separably algebraically closed field and let `R` be a `k`-algebra. Then `R` is
geometrically connected over `k` if and only if `Spec R` is connected. -/
@[stacks 037U]
theorem _root_.Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum
    (k : Type u) (R : Type v) [Field k] [IsSepClosed k] [CommRing R] [Algebra k R] :
    Algebra.IsGeometricallyConnected k R ↔ ConnectedSpace (PrimeSpectrum R) := by
  rw [Algebra.isGeometricallyConnected_iff_forall_finite_separable]
  exact ⟨fun h ↦ (connectedSpace_primeSpectrum_tensorProduct_iff k k R
      (IsSepClosed.algebraMap_bijective k k)).mp (h k),
    fun h K _ _ _ _ ↦ (connectedSpace_primeSpectrum_tensorProduct_iff k K R
      (IsSepClosed.algebraMap_bijective k K)).mpr h⟩

end DCAG.RingTheory.SepClosedConnected
