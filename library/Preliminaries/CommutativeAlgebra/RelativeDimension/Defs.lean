/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RelativeDimension/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Order.CompletePartialOrder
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
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative dimension of a ring map

## Main definitions

* `Algebra.relativeDimensionAt`: the relative dimension `dim_𝔮(S/R)` at a prime `𝔮` of `S`, the
  dimension at `𝔮` of the fibre of `Spec S → Spec R` through `𝔮`.
* `Algebra.relativeDimension`: the supremum `dim(S/R)` of these.

## Implementation notes

The fibre is a subspace of `Spec S`; it is homeomorphic to `Spec (κ(𝔭) ⊗_R S)` by
`PrimeSpectrum.preimageHomeomorphFiber`.

## References

* [Stacks Project, Tag 00QD](https://stacks.math.columbia.edu/tag/00QD)
-/

@[expose] public section

namespace Algebra

/-- The *relative dimension of `S/R` at a prime `𝔮` of `S`*, `dim_𝔮(S/R)`: the dimension at `𝔮` of
the fibre of `Spec S → Spec R` through `𝔮`. -/
@[stacks 00QD, ega "IV 17.10.1" "affine case", sga "3 XI 1.9" "special case"]
noncomputable def relativeDimensionAt (R : Type*) {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (𝔮 : Ideal S) [𝔮.IsPrime] : WithBot ℕ∞ :=
  topologicalKrullDimAt
    ↥(PrimeSpectrum.comap (algebraMap R S) ⁻¹'
        {PrimeSpectrum.comap (algebraMap R S) ⟨𝔮, ‹_›⟩}) ⟨⟨𝔮, ‹_›⟩, rfl⟩

/-- The *relative dimension of `S/R`*, `dim(S/R)`: the supremum of `dim_𝔮(S/R)` over the primes `𝔮`
of `S`. It is `-∞` if and only if `S = 0`. -/
@[stacks 00QD]
noncomputable def relativeDimension (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : WithBot ℕ∞ :=
  ⨆ 𝔮 : PrimeSpectrum S, relativeDimensionAt R 𝔮.asIdeal

end Algebra
