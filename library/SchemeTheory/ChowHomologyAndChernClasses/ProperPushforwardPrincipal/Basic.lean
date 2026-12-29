/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# The degree of a principal divisor on a proper curve

Let `C = (S, δ)` be a Chow situation whose base is the spectrum of a field `K`, with `δ = 0`,
and let `c : X ⟶ S` be proper with `X` integral of delta-dimension one — a proper curve over
`K`. Stacks 02RU says that for a nonzero rational function `f` on `X`

  `∑_{x ∈ X closed} [κ(x) : K] · ord_{𝒪_{X,x}}(f) = 0`,

equivalently `c_*div(f) = 0`.

This file supplies the parts of that statement that do not need the graph construction of
Stacks 02RQ.

* The *equivalence of the two forms*. Over a one-point base the pushforward of a cycle has a
  single coefficient, the total weighted degree of the cycle, and at every point carrying a
  nonzero coefficient of `div(f)` the delta-dimension is preserved, so that the weight really
  is the residue-field degree. Hence `c_*div(f) = 0` if and only if the displayed sum vanishes
  (`DCAG.Chow.properPushforward_principalDivisorCycle_eq_zero_iff`). The sum itself is named
  `DCAG.Chow.principalDivisorDegree`.
* That `f ↦ deg div(f)` is a *homomorphism*: the degree of a principal divisor is additive in
  the rational function (`DCAG.Chow.principalDivisorDegree_mul`), so Stacks 02RU need only be
  checked on a generating set of `R(X)^*`.
* The *reduction along a proper dominant morphism*, which is the step the Stacks proof takes
  after the graph construction. If `p : X ⟶ Y` is proper and dominant with `Y` integral, also
  of delta-dimension one over the base, then

    `deg div_X(f) = deg div_Y(Nm_{R(Y)}^{R(X)}(f))`

  (`DCAG.Chow.principalDivisorDegree_norm`), by the norm formula of Stacks 02RT and the
  functoriality of proper pushforward (Stacks 02R5). Consequently Stacks 02RU for `X` follows
  from Stacks 02RU for `Y`
  (`DCAG.Chow.properPushforward_principalDivisorCycle_eq_zero_of_properDominant`). Taking `Y`
  to be the projective line is how Stacks 02RU is proved; see the implementation notes.

## Main results

* `AlgebraicGeometry.Scheme.ord_one` — the order of vanishing of `1` is zero.

## Implementation notes

### Where Stacks 02RU itself is

Stacks 02RU is not proved in this file, and no declaration here carries its tag; it is
`DCAG.Chow.principalDivisorDegree_eq_zero` in
`SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.NormalizationDescent`.

The source proves it by the graph construction of Stacks 02RQ, which is not in this repository.
The route actually taken avoids it: normalize, so that
`DCAG.Chow.principalDivisorDegree_norm` descends the degree from the normalization to `X` with
the norm acting trivially, because the normalization is birational
(`DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational`); on the normal curve a
nonconstant regular function on a dense affine open is a rational map to `ℙ¹_K`
(`DCAG.Chow.exists_isDominant_partialMap_to_projectiveLine`) and extends to a morphism by
Stacks 0BXZ (`AlgebraicGeometry.toRationalMap_bijective`), which is proper because `X` is proper
over `K` and `ℙ¹_K` is separated over `K`; and the projective-line case is
`DCAG.Chow.principalDivisorDegree_projectiveLine_eq_zero`.

The norm formula of Stacks 02RT, which the Stacks proof uses for the second step, **is**
available in this repository as `DCAG.Chow.properPushforward_principalDivisorCycle`; that is
what `DCAG.Chow.principalDivisorDegree_norm` rests on.

### Local Noetherianity

`AlgebraicGeometry.Scheme.ord` is stated for a locally Noetherian integral scheme, so every
statement mentioning it carries `[IsLocallyNoetherian X]` as an instance hypothesis even where
that follows from the locally finite-type morphism to the locally Noetherian base; this is the
convention of `DCAG.Chow.principalDivisorCycle_apply`.

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 02RQ](https://stacks.math.columbia.edu/tag/02RQ)
* [Stacks Project, Tag 02R5](https://stacks.math.columbia.edu/tag/02R5)
* [Stacks Project, Tag 02RP](https://stacks.math.columbia.edu/tag/02RP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The order of vanishing of the constant rational function `1` is zero at every point, the
companion of `AlgebraicGeometry.Scheme.ord_zero`. -/
@[simp]
theorem ord_one {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (x : X) :
    X.ord (1 : X.functionField) x = 0 := by
  have h := X.ord_mul (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

end AlgebraicGeometry.Scheme

namespace DCAG.Chow

/-! ### The degree of a principal divisor -/

/-- On a compact scheme the prime divisors of a rational function are finite in number: local
finiteness of the support of `ord(f)`, which is Stacks 02RL, upgrades to finiteness. -/
theorem finite_support_ord {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] (f : X.functionField) : (Function.support (X.ord f)).Finite := by
  simpa using (locallyFiniteSupport_ord X f).finite_inter_support_of_isCompact
    (W := (Set.univ : Set X)) isCompact_univ

end DCAG.Chow

end
