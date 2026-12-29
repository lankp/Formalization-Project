/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/UniformizerDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Field
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The differential of a uniformizer on a smooth curve

Let `X` be a scheme over a field `k`, smooth at a closed point `x` with one-dimensional fibre
through `x` and with separable residue field at `x`. Then the stalk at `x` of the sheaf of
relative differentials of `X` over `k` is free of rank one, and the differential of any
uniformizer of the local ring `𝒪_{X,x}` is a basis of it.

## Implementation notes

A uniformizer is specified by the equation `maximalIdeal 𝒪_{X,x} = Ideal.span {s}`, and a local
section `a` representing `s` is supplied together with the equation on germs; every element of a
stalk admits such a representative. Smoothness of relative dimension one at `x` is expressed by
`AlgebraicGeometry.InfinitesimalLifting.SmoothAt` together with local dimension one of the
scheme-theoretic fibre through `x`. Freeness is stated as a linear equivalence
`𝒪_{X,x} ≃ₗ[𝒪_{X,x}] Ω_{X⁄k, x}` carrying `1` to the prescribed differential, which records the
generator rather than an unspecified basis vector.

The base ring of the differentials is changed from the local ring `𝒪_{Spec k, f x}` of the base,
over which `DCAG.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquiv` states
the identification of the stalk, to `k` itself; the comparison is an isomorphism because the
structure sheaf of `Spec k` has constant stalk `k`, so `𝒪_{Spec k, f x}` is a localization of `k`
at the trivial submonoid.

## References

* [Stacks Project, Tag 0C1E](https://stacks.math.columbia.edu/tag/0C1E)
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing Opposite
open DCAG.RelativeDifferentialStalk DCAG.RelativeDifferentialStalkMap
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- **The scheme-theoretic fibre of a morphism to the spectrum of a field is the whole source**,
so local dimension is computed in either. -/
theorem topologicalKrullDimAt_fiber_eq {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = topologicalKrullDimAt X x := by
  let e : (f ⁻¹' {f x}) ≃ₜ X :=
    (Homeomorph.setCongr (by ext z; simp [Subsingleton.elim (f z) (f x)])).trans
      (Homeomorph.Set.univ X)
  have he : e ((f.fiberHomeo (f x)) (f.asFiber x)) = x := f.fiberι_asFiber x
  simpa only [Homeomorph.trans_apply, he] using topologicalKrullDimAt_eq_of_homeomorph
    ((f.fiberHomeo (f x)).trans e) (f.asFiber x)

end AlgebraicGeometry

end
