/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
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
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Geometric connectedness of an affine scheme

Let `A` be a commutative algebra over a field `k`. The scheme `Spec A` is geometrically connected
over `Spec k` if and only if the algebra `A` is geometrically connected over `k`.

## Main results

* `AlgebraicGeometry.geometricallyConnected_spec_iff`: the statement above.

## References

* [Stacks Project, Tag 0386](https://stacks.math.columbia.edu/tag/0386)
-/

@[expose] public section

open CommRingCat

namespace AlgebraicGeometry

universe u

/-- The spectrum of a commutative algebra over a field is geometrically connected if and only if the
algebra is. -/
@[stacks 0386]
theorem geometricallyConnected_spec_iff (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k A))) ↔
      Algebra.IsGeometricallyConnected k A := by
  rw [AlgebraicGeometry.geometricallyConnected_iff,
    AlgebraicGeometry.geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  have e (K : Type u) [Field K] [Algebra k K] :=
    (Scheme.homeoOfIso (pullbackSpecIso k A K)).connectedSpace_iff.trans
      (PrimeSpectrum.homeomorphOfRingEquiv
        (Algebra.TensorProduct.comm k A K).toRingEquiv).connectedSpace_iff
  exact ⟨fun h ↦ ⟨fun K _ _ ↦ (e K).mp (h K)⟩,
    fun h K _ _ ↦ (e K).mpr (h.connectedSpace_primeSpectrum_tensorProduct K)⟩

end AlgebraicGeometry
