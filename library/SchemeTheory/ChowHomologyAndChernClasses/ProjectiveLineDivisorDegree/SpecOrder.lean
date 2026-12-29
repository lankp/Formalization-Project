/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/SpecOrder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# The order of vanishing on the spectrum of a principal ideal domain

Let `A` be a principal ideal domain which is not a field. The points of `Spec A` of codimension
one are exactly the ones cut out by an irreducible element, and at such a point the order of
vanishing of an element of `A`, read in the function field of `Spec A`, is the multiplicity of
that irreducible element in it.

This is the affine half of the dictionary that identifies the degree of a principal divisor on
the projective line with the arithmetic of `RatFunc k` as computed in
`StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardDivisor`: for `A = k[T]` the closed points
are the monic irreducible polynomials, and `AlgebraicGeometry.Scheme.ord` at the point of a monic
irreducible `p` is `DCAG.Chow.ordAt p`.

## Implementation notes

### Why `DCAG.Chow.specAlgebraMap` exists

`CommRingCat.of` forks instance synthesis: the instance
`Algebra ↑R (Spec R).functionField` is found for an abstract `R : CommRingCat` and is **not**
found for `R = CommRingCat.of (Polynomial k)`, because the coercion of `CommRingCat.of` unfolds
and the discrimination tree then misses the instance. Every statement below therefore speaks of
`DCAG.Chow.specAlgebraMap`, whose type mentions no `Algebra` instance at all, so that the
statements can be instantiated at a concrete ring. The same consideration is why
`DCAG.Chow.specFunctionFieldEquiv` is a `RingEquiv` rather than an `AlgEquiv`.

### The order of vanishing through the localization

`AlgebraicGeometry.Scheme.ord` is defined from `Ring.ordFrac` of the stalk. The stalk of
`Spec A` at a point is the localization of `A` at the corresponding prime
(`AlgebraicGeometry.Spec.stalkIso`), and that identification carries the germ of a global section
to the image of the corresponding element of `A`
(`AlgebraicGeometry.Spec.algebraMap_stalkIso_inv`). So the computation reduces to `Ring.ord` in
the localization, which is a discrete valuation ring because `A` is a Dedekind domain, and there
the order of `ϖ ^ n * unit` is `n` (`DCAG.Chow.ord_unit_mul_pow`).

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Polynomial
open UniqueFactorizationMonoid

universe u

namespace DCAG.Chow

/-! ### The spectrum of a principal ideal domain -/

section Spec

variable (A : CommRingCat.{u}) [IsDomain ↑A]

/-- The spectrum of a nontrivial ring has a point, namely the zero ideal of a domain. -/
instance nonemptyTopSpec : Nonempty ((⊤ : (Spec A).Opens) : Type u) :=
  ⟨⟨(⊥ : PrimeSpectrum ↑A), trivial⟩⟩

/-- The order of vanishing of the constant `1` is zero. -/
theorem ord_one_functionField {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [IsLocallyNoetherian X] (x : X) : X.ord (1 : X.functionField) x = 0 := by
  have h := Scheme.ord_mul (X := X) (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

/-- The order of vanishing of an inverse is the negative of the order of vanishing. -/
theorem ord_inv_functionField {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [IsLocallyNoetherian X] {f : X.functionField} (hf : f ≠ 0) (x : X) :
    X.ord f⁻¹ x = -X.ord f x := by
  have h := Scheme.ord_mul (X := X) (x := x) (f := f) (g := f⁻¹) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one_functionField] at h
  omega

end Spec

end DCAG.Chow

end
